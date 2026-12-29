// reachtx_tip.rs: Lemma 15 of "Arcs and spirals without inscribed squares" with an explicit number, T_0 = 1.
// For every T >= 1 the squares of the lemma are close to the limit square S*; this program replaces the
// compactness argument of the paper by a computation. No theorem of the paper uses it.
//
// Independent of refbeads.rs, whose section "TIP" makes a similar check: a different interval module (reachtb_iv.rs), a different
// parametrisation of the squares (a = a corner on the cap, c = the OPPOSITE corner; refbeads used the adjacent corner),
// a different membership test (monotone-in-eta cap cells with binary search), a different tube tolerance (1e-12), and
// an explicit planted-square validation away from S*.
//
// Sections (all certified, outward-rounded f64 intervals; nothing floating point is concluded):
//   V   validation block (interval self-test, exp series known value + NEGATIVE, membership known answers + NEGATIVE,
//       the limit square S* kept in both descriptions, a planted square away from S* is found (not discarded),
//       the cone certificate fails for a too-wide window (NEGATIVE)).  Abort on failure.
//   K   constants for T = 1 (the worst case; every bound below is monotone in T): h(2 pi), l(2 pi) h(2 pi),
//       l(3 pi) h(2 pi), |d0| >= 1.4 on the cap of U_0; the resulting C^1 tube widths, compared with the tolerance TD.
//   C   cone certificate on U_0: cap parameters with eta-difference <= W0 have velocities at angle <= pi/2 - 0.01.
//   B   branch and bound: a on the cap of U_0 (tube TD), c the opposite corner on ray0 / ray1 / cap (tube TD), side in
//       [0.1, 2.001]; the other two corners must be within TD of U_0 in the window xi >= -4.5.  Every terminal box must
//       lie within 0.02 of the corners of S* = [-1,0] x [0,1].
#![allow(clippy::needless_range_loop)]
#[path = "reachtb_iv.rs"]
mod iv;
use iv::I;

const TD: f64 = 1e-12; // tube tolerance in each coordinate (the true deviation of U_T from U_0 is < 1e-35, section K)
const SW: f64 = 4.5; // window: rays with 0 <= s <= SW (xi in [-SW, 0])
const NCELL: usize = 1 << 14;

fn iv(a: f64, b: f64) -> I {
    I::new(a, b)
}
fn ipt(x: f64) -> I {
    I::pt(x)
}

// ---------- exp of a point 0 <= x <= 8 by its Taylor series with a rigorous tail bound ----------
fn exp_pos(x: f64) -> I {
    assert!((0.0..=8.0).contains(&x));
    let xi = ipt(x);
    let mut term = ipt(1.0);
    let mut sum = ipt(1.0);
    let n = 60;
    for k in 1..=n {
        term = term.mul(xi).div(ipt(k as f64));
        sum = sum.add(term);
    }
    // tail sum_{k>n} x^k/k! <= term_n * (x/(n+1)) / (1 - x/(n+1)) <= 2 term_n x/(n+1) (x/(n+1) <= 1/2)
    let tail = term.mul(xi).div(ipt((n + 1) as f64)).scale(2.0);
    sum.add(iv(0.0, tail.hi))
}
fn sinh_pos(x: f64) -> I {
    let e = exp_pos(x);
    e.sub(ipt(1.0).div(e)).scale(0.5)
}
fn cosh_pos(x: f64) -> I {
    let e = exp_pos(x);
    e.add(ipt(1.0).div(e)).scale(0.5)
}

// ---------- the limit curve U_0 (scaled coordinates xi, eta of ns_bead.tex) ----------
fn cap0(t: I) -> (I, I) {
    // xi = 2 t (1 - t), eta = 3 t^2 - 2 t^3 = t^2 (3 - 2 t)
    let one = ipt(1.0);
    let xi = t.mul(one.sub(t)).scale(2.0);
    let eta = t.sqr().mul(ipt(3.0).sub(t.scale(2.0)));
    (xi, eta)
}
fn capd0(t: I) -> (I, I) {
    let one = ipt(1.0);
    (ipt(2.0).sub(t.scale(4.0)), t.mul(one.sub(t)).scale(6.0))
}

struct Cells {
    tl: Vec<f64>,   // cell i is [tl[i], tl[i+1]]
    elo: Vec<f64>,  // eta enclosure lower end (eta increasing in t on [0,1])
    ehi: Vec<f64>,
    xi: Vec<I>,     // xi enclosure on the cell
    d: Vec<(I, I)>, // velocity enclosure on the cell
}
fn make_cells() -> Cells {
    let mut tl = Vec::with_capacity(NCELL + 1);
    for i in 0..=NCELL {
        tl.push(i as f64 / NCELL as f64); // exact dyadic
    }
    let mut elo = vec![0.0; NCELL];
    let mut ehi = vec![0.0; NCELL];
    let mut xi = vec![ipt(0.0); NCELL];
    let mut d = vec![(ipt(0.0), ipt(0.0)); NCELL];
    for i in 0..NCELL {
        let t = iv(tl[i], tl[i + 1]);
        // eta is increasing on [0,1] (eta' = 6t(1-t) >= 0): endpoint enclosures bound the cell
        elo[i] = cap0(ipt(tl[i])).1.lo;
        ehi[i] = cap0(ipt(tl[i + 1])).1.hi;
        xi[i] = cap0(t).0;
        d[i] = capd0(t);
    }
    Cells { tl, elo, ehi, xi, d }
}

type P2 = (I, I);
fn meets(a: I, b: I) -> bool {
    a.lo <= b.hi && b.lo <= a.hi
}
fn widen(a: I, e: f64) -> I {
    iv(iv::dn(a.lo - e), iv::up(a.hi + e))
}

/// conservative: false only if no point of U_0 in the window (rays with s <= SW, the closed cap) lies within tol of
/// the box q in each coordinate.  `extra` are planted points (validation only).
fn near_u0(cs: &Cells, q: P2, tol: f64, extra: &[(f64, f64)]) -> bool {
    let qx = widen(q.0, tol);
    let qy = widen(q.1, tol);
    for &(x, y) in extra {
        if qx.contains(x) && qy.contains(y) {
            return true;
        }
    }
    let rayx = iv(-SW, 0.0);
    if meets(qy, ipt(0.0)) && meets(qx, rayx) {
        return true;
    }
    if meets(qy, ipt(1.0)) && meets(qx, rayx) {
        return true;
    }
    if qy.hi < 0.0 || qy.lo > 1.0 || qx.hi < 0.0 || qx.lo > 0.5000001 {
        return false;
    }
    // first cell with ehi >= qy.lo
    let (mut lo, mut hi) = (0usize, NCELL);
    while lo < hi {
        let m = (lo + hi) / 2;
        if cs.ehi[m] < qy.lo {
            lo = m + 1;
        } else {
            hi = m;
        }
    }
    let mut i = lo;
    while i < NCELL && cs.elo[i] <= qy.hi {
        if meets(cs.xi[i], qx) {
            return true;
        }
        i += 1;
    }
    false
}

/// a point of piece k at parameter u (interval), plus the tube: k = 0 ray0 (xi = -u, eta = 0, u in [0,SW]),
/// k = 1 ray1 (xi = -u, eta = 1), k = 2 cap (u = tau in [0,1])
fn piece_pt(k: usize, u: I, tol: f64) -> P2 {
    let e = iv(-tol, tol);
    let p = match k {
        0 => (u.neg(), ipt(0.0)),
        1 => (u.neg(), ipt(1.0)),
        _ => cap0(u),
    };
    (p.0.add(e), p.1.add(e))
}

/// the two other corners of the square with opposite corners a, c
fn others(a: P2, c: P2) -> (P2, P2) {
    let mx = a.0.add(c.0).scale(0.5);
    let my = a.1.add(c.1).scale(0.5);
    let hx = c.0.sub(a.0).scale(0.5);
    let hy = c.1.sub(a.1).scale(0.5);
    // J(hx, hy) = (-hy, hx)
    ((mx.sub(hy), my.add(hx)), (mx.add(hy), my.sub(hx)))
}

const SSTAR: [(f64, f64); 4] = [(-1.0, 0.0), (0.0, 0.0), (0.0, 1.0), (-1.0, 1.0)];
/// every corner box within 0.02 (each coordinate) of a distinct corner of S*
fn near_sstar(corners: &[P2; 4]) -> bool {
    let mut used = [false; 4];
    for q in corners.iter() {
        let mut found = false;
        for (j, &(x, y)) in SSTAR.iter().enumerate() {
            if !used[j] && q.0.lo >= x - 0.02 && q.0.hi <= x + 0.02 && q.1.lo >= y - 0.02 && q.1.hi <= y + 0.02 {
                used[j] = true;
                found = true;
                break;
            }
        }
        if !found {
            return false;
        }
    }
    true
}

#[derive(Default, Debug, Clone, Copy)]
struct Stat {
    off: u64,
    small: u64,
    large: u64,
    near: u64,
    stray: u64,
    boxes: u64,
}

/// branch and bound over (tau_a, u_c) with a on the cap and c on piece kc; terminal width wmin.
/// Returns statistics and the first stray terminal boxes.
fn bnb(cs: &Cells, kc: usize, ta0: I, uc0: I, tol: f64, wmin: f64, extra: &[(f64, f64)], smin: f64, smax: f64) -> (Stat, Vec<(I, I)>) {
    let mut st = Stat::default();
    let mut strays = Vec::new();
    let mut stack = vec![(ta0, uc0)];
    let d2min = 2.0 * smin * smin;
    let d2max = 2.0 * smax * smax;
    while let Some((ta, uc)) = stack.pop() {
        st.boxes += 1;
        let a = piece_pt(2, ta, tol);
        let c = piece_pt(kc, uc, tol);
        let d2 = c.0.sub(a.0).sqr().add(c.1.sub(a.1).sqr());
        if d2.hi < d2min {
            st.small += 1;
            continue;
        }
        if d2.lo > d2max {
            st.large += 1;
            continue;
        }
        let (q1, q2) = others(a, c);
        if !near_u0(cs, q1, tol, extra) || !near_u0(cs, q2, tol, extra) {
            st.off += 1;
            continue;
        }
        if ta.w() < wmin && uc.w() < wmin {
            if near_sstar(&[a, q1, c, q2]) {
                st.near += 1;
            } else {
                st.stray += 1;
                if strays.len() < 8 {
                    strays.push((ta, uc));
                }
            }
            if st.near + st.stray > 5_000_000 {
                println!("  too many terminal boxes; stopped. Nothing is claimed.");
                st.stray += 1;
                return (st, strays);
            }
            continue;
        }
        if ta.w() >= uc.w() {
            let m = ta.mid();
            stack.push((iv(ta.lo, m), uc));
            stack.push((iv(m, ta.hi), uc));
        } else {
            let m = uc.mid();
            stack.push((ta, iv(uc.lo, m)));
            stack.push((ta, iv(m, uc.hi)));
        }
    }
    (st, strays)
}

/// cone certificate: for all cells i <= j with elo[j] - ehi[i] <= w0 (all pairs of cap parameters t1 <= t2 with
/// eta(t2) - eta(t1) <= w0 lie in such pairs), d_i . d_j >= c |d_i| |d_j| with c = 0.01. Returns the least margin
/// dot - c |d_i||d_j| (lower end) over those pairs.
fn cone_cert(cs: &Cells, w0: f64) -> f64 {
    let c = ipt(0.01);
    let mut least = f64::INFINITY;
    let norms: Vec<I> = cs.d.iter().map(|d| d.0.sqr().add(d.1.sqr()).sqrt()).collect();
    // coarse blocks to keep the pair loop affordable: merge cells by 16
    let blk = 16usize;
    let nb = NCELL / blk;
    let mut bd = Vec::with_capacity(nb);
    let mut bn = Vec::with_capacity(nb);
    let mut belo = Vec::with_capacity(nb);
    let mut behi = Vec::with_capacity(nb);
    for b in 0..nb {
        let mut d = cs.d[b * blk];
        let mut n = norms[b * blk];
        for i in b * blk..(b + 1) * blk {
            d = (d.0.hull(cs.d[i].0), d.1.hull(cs.d[i].1));
            n = n.hull(norms[i]);
        }
        bd.push(d);
        bn.push(n);
        belo.push(cs.elo[b * blk]);
        behi.push(cs.ehi[(b + 1) * blk - 1]);
    }
    for i in 0..nb {
        for j in i..nb {
            if belo[j] - behi[i] > w0 {
                break; // elo increasing in j
            }
            let dot = bd[i].0.mul(bd[j].0).add(bd[i].1.mul(bd[j].1));
            let rhs = c.mul(bn[i]).mul(bn[j]);
            let m = dot.sub(rhs).lo;
            if m < least {
                least = m;
            }
        }
    }
    least
}

fn main() {
    println!("reachtx_tip: an explicit form of Lemma 15, for every T >= 1");
    println!("tube tolerance TD = {:e} per coordinate; window xi >= -{}; cap cells {}", TD, SW, NCELL);
    println!();
    println!("VALIDATION");
    let mut ok = iv::selftest();
    // exp series
    let e1 = exp_pos(1.0);
    let ev = e1.contains(std::f64::consts::E) && e1.w() < 1e-13 && !e1.contains(2.71828);
    let ep = exp_pos(std::f64::consts::PI);
    let evp = ep.contains(23.140692632779267) && ep.w() < 1e-12;
    println!("  {} exp series: exp(1) contains e, width {:.1e}; NEGATIVE: excludes 2.71828; exp(pi) contains 23.1406926327792 (libm, sanity)", if ev && evp { "PASS" } else { "FAIL" }, e1.w());
    ok &= ev && evp;
    let cs = make_cells();
    // membership known answers and negatives
    let pp = |x: f64, y: f64| (ipt(x), ipt(y));
    let m1 = near_u0(&cs, pp(0.5, 0.5), 0.0, &[]) && near_u0(&cs, pp(-1.0, 1.0), 0.0, &[]) && near_u0(&cs, pp(-4.4, 0.0), 0.0, &[]) && near_u0(&cs, pp(0.0, 1.0), 0.0, &[]);
    let m2 = !near_u0(&cs, pp(0.3, 0.5), 1e-6, &[]) && !near_u0(&cs, pp(-1.0, 0.5), 1e-6, &[]) && !near_u0(&cs, pp(-4.6, 0.0), 1e-6, &[]) && !near_u0(&cs, pp(0.5, 0.52), 1e-6, &[]) && !near_u0(&cs, pp(0.2, 1.0 + 1e-5), 1e-6, &[]);
    // cap(0.3) exactly: xi = 0.42, eta = 0.27 - 0.054 = 0.216
    let m3 = near_u0(&cs, pp(0.42, 0.216), 0.0, &[]) && !near_u0(&cs, pp(0.42 + 1e-4, 0.216), 1e-6, &[]);
    println!("  {} membership: (0.5,0.5), (-1,1), (-4.4,0), (0,1), cap(0.3) = (0.42,0.216) on U_0; NEGATIVE: (0.3,0.5), (-1,0.5), (-4.6,0) [outside window], (0.5,0.52), (0.2,1+1e-5), (0.4201,0.216) not within 1e-6", if m1 && m2 && m3 { "PASS" } else { "FAIL" });
    ok &= m1 && m2 && m3;
    // S* kept: description 1: a = cap(0) = (0,0), c = (-1,1) on ray1 (u = 1); description 2: a = cap(1) = (0,1), c = (-1,0) on ray0
    let mut keep = true;
    for &w in &[1e-2f64, 1e-4, 1e-6, 1e-8] {
        for &(ta, kc, uc) in &[(0.0f64, 1usize, 1.0f64), (1.0, 0, 1.0)] {
            let ti = iv((ta - w).max(0.0), (ta + w).min(1.0));
            let ui = iv(uc - w, uc + w);
            let (st, _) = bnb(&cs, kc, ti, ui, TD, 2.0 * w, &[], 0.1, 2.001);
            keep &= st.near + st.stray > 0;
        }
    }
    println!("  {} the limit square S* = [-1,0]x[0,1] is kept (not discarded) in both descriptions, boxes of widths 1e-2..1e-8", if keep { "PASS" } else { "FAIL" });
    ok &= keep;
    // planted square away from S*: a = cap(0.5) = (0.5,0.5), c = (-0.6,1) on ray1 (u = 0.6); the other corners
    // (-0.3,0.2) and (0.2,1.3) are planted as extra points of the curve.  The full branch and bound must report
    // terminal boxes away from S* containing (0.5, 0.6), i.e. it must NOT discard the planted square.
    let extra = [(-0.3f64, 0.2f64), (0.2, 1.3)];
    let (stp, strp) = bnb(&cs, 1, iv(0.0, 1.0), iv(0.0, SW), TD, 1e-7, &extra, 0.1, 2.001);
    let found = strp.iter().any(|(t, u)| t.contains(0.5) && u.contains(0.6)) || stp.stray > 0 && {
        // the stray list is capped at 8; re-run on a small window to make sure the planted one is among the strays
        let (s2, l2) = bnb(&cs, 1, iv(0.49, 0.51), iv(0.59, 0.61), TD, 1e-7, &extra, 0.1, 2.001);
        s2.stray > 0 && l2.iter().any(|(t, u)| t.contains(0.5) && u.contains(0.6))
    };
    println!("  {} planted square (corners (0.5,0.5) cap, (-0.6,1) ray1, planted (-0.3,0.2), (0.2,1.3)): kept as {} terminal box(es) away from S* (full run: {} boxes)", if found { "PASS" } else { "FAIL" }, stp.stray, stp.boxes);
    ok &= found;
    // NEGATIVE for the cone certificate: a window of 0.9 in eta must fail (the cap turns by pi)
    let negc = cone_cert(&cs, 0.9) < 0.0;
    println!("  {} cone certificate NEGATIVE: with an eta-window of 0.9 the certificate fails (least margin < 0)", if negc { "PASS" } else { "FAIL" });
    ok &= negc;
    if !ok {
        println!("ABORT: validation failed");
        std::process::exit(1);
    }
    println!("VALIDATION PASSED");
    println!();

    // ---------- K: constants at T = 1 ----------
    println!("K  constants (T = 1 is the worst case: h_+ = h(2 pi T), l(p_e) h_+ and l(p_e + pi) h_+ decrease in T)");
    let pi = std::f64::consts::PI;
    let sh = sinh_pos(pi); // sinh(pi)
    let ln_h2pi = sh.scale(-8.0); // ln h(2 pi) = -8 sinh(pi)
    let l2pi = cosh_pos(pi).scale(4.0); // l(2 pi) = 4 cosh(pi)
    let l3pi = cosh_pos(1.5 * pi).scale(4.0); // l(3 pi) = 4 cosh(3 pi / 2)  (point 1.5*pi rounded; cosh increasing, see below)
    // 1.5*pi in f64 may be below 3pi/2 by an ulp; use cosh at next_up for an upper bound
    let l3pi_up = cosh_pos((1.5 * pi).next_up()).scale(4.0);
    let ln_hp = ln_h2pi.hi; // upper bound of ln h_+
    let hp_bd = 1.2e-40f64;
    let c1 = ln_hp < iv::ln_pt(hp_bd).lo;
    let lam_bd = 4e-39f64; // l(2pi) h(2pi)
    let c2 = iv::ln(l2pi).hi + ln_hp < iv::ln_pt(lam_bd).lo;
    let lamp_bd = 2e-38f64; // l(3pi) h(2pi)
    let c3 = iv::ln(l3pi_up.hull(l3pi)).hi + ln_hp < iv::ln_pt(lamp_bd).lo;
    println!("  sinh(pi) in [{:.15}, {:.15}], ln h(2 pi) <= {:.6}, l(2 pi) <= {:.6}, l(3 pi) <= {:.6}", sh.lo, sh.hi, ln_hp, l2pi.hi, l3pi_up.hi);
    println!("  {} h_+ <= h(2 pi) < {:e};  {} Lambda = l(p_e) h_+ <= l(2 pi) h(2 pi) < {:e};  {} Lambda' = l(p_e + pi) h_+ <= l(3 pi) h(2 pi) < {:e}",
        if c1 { "CERT" } else { "FAIL" }, hp_bd, if c2 { "CERT" } else { "FAIL" }, lam_bd, if c3 { "CERT" } else { "FAIL" }, lamp_bd);
    // |d0| >= 1.4 on the cap
    let mut dmin = f64::INFINITY;
    for i in 0..NCELL {
        let n2 = cs.d[i].0.sqr().add(cs.d[i].1.sqr());
        dmin = dmin.min(n2.lo);
    }
    let c4 = dmin >= 1.96;
    println!("  {} |d0|^2 >= {:.6} >= 1.96 on the cap of U_0 (d0 = (2 - 4t, 6t(1-t)))", if c4 { "CERT" } else { "FAIL" }, dmin);
    // tube widths: position <= 10 h_+ + 5 (Lambda + Lambda'), direction angle <= 3 (Lambda + Lambda' + 4.5 h_+) + 6 Lambda
    let pos = ipt(10.0).mul(ipt(hp_bd)).add(ipt(5.0).mul(ipt(lam_bd).add(ipt(lamp_bd))));
    let ang = ipt(3.0).mul(ipt(lam_bd).add(ipt(lamp_bd)).add(ipt(4.5).mul(ipt(hp_bd)))).add(ipt(6.0).mul(ipt(lam_bd)));
    let c5 = pos.hi < TD && ang.hi < 1e-3;
    println!("  {} C^1 tube of U_T about U_0 in the window (K): position deviation <= {:.3e} < TD = {:e}; direction deviation <= {:.3e} rad", if c5 { "CERT" } else { "FAIL" }, pos.hi, TD, ang.hi);
    // h_+/eps <= 2.0001 and the scaled side bound 1.00002 * 2.0001 < 2.001: eps >= (1 - e^{-4 pi}) h_+ / (2 sqrt(1 + h_+))
    let epi = exp_pos(pi); // pi rounded below: exp(pi_f64) <= e^pi, so 1/exp(pi_f64)^4 >= e^{-4 pi} (an upper bound, as needed)
    let em4pi = ipt(1.0).div(epi.sqr().sqr());
    let ratio = ipt(2.0).mul(ipt(1.0).add(ipt(hp_bd)).sqrt()).div(ipt(1.0).sub(em4pi.scale(1.0001)));
    let side = ipt(1.00002).mul(ratio);
    let c6 = ratio.hi <= 2.0001 && side.hi < 2.001;
    println!("  {} h_+/eps <= {:.9} <= 2.0001; scaled side <= 1.00002 h_+/eps <= {:.9} < 2.001; corners within 1.5 h_+/eps <= {:.6} < {} of the cap", if c6 { "CERT" } else { "FAIL" }, ratio.hi, side.hi, 1.5 * ratio.hi, SW - 1.0);
    let kok = c1 && c2 && c3 && c4 && c5 && c6;
    println!();

    // ---------- C: cone certificate ----------
    // small squares (scaled side < 0.1): corners within 0.1 sqrt 2 < 0.141422 of the cap corner; partners within 2 TD more;
    // eta-window of the partners: width 2 * (0.141422 + 4 TD) < 0.28285 <= W0
    let w0 = 0.2830;
    let marg = cone_cert(&cs, w0);
    let cok = marg > 0.0;
    println!("C  {} cone certificate: for cap parameters t1 <= t2 of U_0 with eta(t2) - eta(t1) <= {} the velocities satisfy d1.d2 >= 0.01 |d1||d2| (least margin {:.4}); the rays have the directions of d0(0), d0(1). So the directions of the sub-arc lie in an arc of length <= pi/2 - 0.0099", if cok { "CERT" } else { "FAIL" }, w0, marg);
    println!();

    // ---------- B: branch and bound ----------
    println!("B  branch and bound: a on the cap (tube {:e}), c = the opposite corner on ray0 / ray1 / cap, scaled side in [0.1, 2.001]", TD);
    let names = ["ray0 (eta = 0)", "ray1 (eta = 1)", "cap"];
    let mut tot = Stat::default();
    let mut bok = true;
    for kc in 0..3usize {
        let dom = if kc == 2 { iv(0.0, 1.0) } else { iv(0.0, SW) };
        let (st, strays) = bnb(&cs, kc, iv(0.0, 1.0), dom, TD, 1e-7, &[], 0.1, 2.001);
        println!("  c on {:15}: boxes {:9}, discarded: off U_0 {:9}, side < 0.1 {:7}, side > 2.001 {:7}; terminal (width < 1e-7): near S* {:6}, away from S* {}",
            names[kc], st.boxes, st.off, st.small, st.large, st.near, st.stray);
        for (t, u) in strays.iter() {
            println!("    UNDECIDED away from S*: tau_a in [{:.10}, {:.10}], u_c in [{:.10}, {:.10}]", t.lo, t.hi, u.lo, u.hi);
        }
        bok &= st.stray == 0;
        tot.boxes += st.boxes;
        tot.off += st.off;
        tot.small += st.small;
        tot.large += st.large;
        tot.near += st.near;
        tot.stray += st.stray;
    }
    println!("  total: boxes {}, off {}, small {}, large {}, near S* {}, away {}", tot.boxes, tot.off, tot.small, tot.large, tot.near, tot.stray);
    println!();
    if kok && cok && bok {
        println!("RESULT (CERTIFIED + the steps by hand in the paper): for every T >= 1, every square of Case S with h_0 <= 2 h_+ and a corner");
        println!("  on the cap of M_T has scaled side >= 0.1 (cone certificate C) and then all four corners within 0.02 of those of S*");
        println!("  (branch and bound B); those are excluded for every T >= 1 by the exact identity of Lemma 15. Hence Lemma 15 holds");
        println!("  with T_0 = 1, in particular at T = 2.");
    } else {
        println!("RESULT: NOT CERTIFIED (K {} C {} B {}). Nothing is claimed.", kok, cok, bok);
        std::process::exit(2);
    }
}
