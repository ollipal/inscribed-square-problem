// Figures of "Limit shapes of spirals without inscribed squares".   Build: rustc -O -o figures figures.rs ; run: ./figures OUTDIR
// Writes fig_three.tex and fig_fold.tex (tikz code, pasted into the paper) and readme-figure.svg.
//
// No theorem of the paper uses this program.  It also finds squares on the spirals r^2 = x, theta = f(x) turns, x in [X1,X2], with the exact
// law f = -k ln|x-e|.  Floating point only proposes; every square that is counted or drawn is certified by a Krawczyk test in interval
// arithmetic (IEEE operations are correctly rounded and the results moved outward by one ulp; ln and atan by series with proved
// remainders).  The search is not exhaustive: the counts are lower bounds.  Validation (known answers, two negative cases) is printed first.
use std::f64::consts::PI;
use std::fmt::Write as _;
#[derive(Clone, Copy, Debug)]
struct I { a: f64, b: f64 }
fn dn(x: f64) -> f64 { x.next_down() }
fn up(x: f64) -> f64 { x.next_up() }
impl I {
    fn p(x: f64) -> I { I { a: x, b: x } }
    fn add(self, o: I) -> I { I { a: dn(self.a + o.a), b: up(self.b + o.b) } }
    fn neg(self) -> I { I { a: -self.b, b: -self.a } }
    fn sub(self, o: I) -> I { self.add(o.neg()) }
    fn mul(self, o: I) -> I {
        let v = [self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b];
        let lo = v.iter().cloned().fold(f64::INFINITY, f64::min);
        let hi = v.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        I { a: dn(lo), b: up(hi) }
    }
    fn inv(self) -> I { assert!(self.a > 0.0 || self.b < 0.0, "division by 0"); I { a: dn(1.0 / self.b), b: up(1.0 / self.a) } }
    fn div(self, o: I) -> I { self.mul(o.inv()) }
    fn sqrt(self) -> I { assert!(self.a >= 0.0); I { a: dn(self.a.sqrt()).max(0.0), b: up(self.b.sqrt()) } }
    fn hull(self, o: I) -> I { I { a: self.a.min(o.a), b: self.b.max(o.b) } }
    fn has(self, x: f64) -> bool { self.a <= x && x <= self.b }
}
fn pi() -> I { I { a: dn(PI), b: up(PI) } }
fn ln2() -> I { let l = std::f64::consts::LN_2; I { a: dn(l), b: up(l) } }
// ln of a point x > 0: x = m 2^e, m in [0.7,1.42), 2 atanh((m-1)/(m+1))
fn ln_pt(x: f64) -> I {
    assert!(x > 0.0 && x.is_finite());
    let mut m = x; let mut e = 0i32;
    while m >= 1.4142 { m *= 0.5; e += 1; }
    while m < 0.7071 { m *= 2.0; e -= 1; }
    let m = I::p(m);
    let z = m.sub(I::p(1.0)).div(m.add(I::p(1.0)));
    let z2 = z.mul(z);
    let mut pw = z; let mut s = I::p(0.0);
    let n = 14;
    for i in 0..n { s = s.add(pw.div(I::p((2 * i + 1) as f64))); pw = pw.mul(z2); }
    // remainder |sum_{i>=n} z^{2i+1}/(2i+1)| <= |z|^{2n+1}/((2n+1)(1-z^2)), 1/(1-z^2) < 1.04
    let r = up(pw.a.abs().max(pw.b.abs()) * 1.05 / (2 * n + 1) as f64);
    s = s.add(I { a: -r, b: r });
    s.mul(I::p(2.0)).add(ln2().mul(I::p(e as f64)))
}
fn ln(x: I) -> I { ln_pt(x.a).hull(ln_pt(x.b)) }
fn atan_pt(t: f64) -> I {
    let mut y = I::p(t);
    let h = 3;
    for _ in 0..h { y = y.div(I::p(1.0).add(I::p(1.0).add(y.mul(y)).sqrt())); }
    let y2 = y.mul(y);
    let mut pw = y; let mut s = I::p(0.0); let n = 14;
    for i in 0..n {
        let q = pw.div(I::p((2 * i + 1) as f64));
        s = if i % 2 == 0 { s.add(q) } else { s.sub(q) };
        pw = pw.mul(y2);
    }
    let r = up(pw.a.abs().max(pw.b.abs()) / (2 * n + 1) as f64); // alternating, |y|<0.2
    s = s.add(I { a: -r, b: r });
    s.mul(I::p((1 << h) as f64))
}
fn atan(x: I) -> I { atan_pt(x.a).hull(atan_pt(x.b)) }

#[derive(Clone, Copy)]
struct J { v: I, d: [I; 3] }
impl J {
    fn c(x: I) -> J { J { v: x, d: [I::p(0.0); 3] } }
    fn var(x: I, i: usize) -> J { let mut j = J::c(x); j.d[i] = I::p(1.0); j }
    fn map(self, v: I, s: I) -> J { J { v, d: [self.d[0].mul(s), self.d[1].mul(s), self.d[2].mul(s)] } }
    fn add(self, o: J) -> J { J { v: self.v.add(o.v), d: [self.d[0].add(o.d[0]), self.d[1].add(o.d[1]), self.d[2].add(o.d[2])] } }
    fn neg(self) -> J { self.map(self.v.neg(), I::p(-1.0)) }
    fn sub(self, o: J) -> J { self.add(o.neg()) }
    fn mul(self, o: J) -> J { let a = self.map(I::p(0.0), o.v); let b = o.map(I::p(0.0), self.v); let mut r = a.add(b); r.v = self.v.mul(o.v); r }
    fn inv(self) -> J { let w = self.v.inv(); self.map(w, w.mul(w).neg()) }
    fn div(self, o: J) -> J { self.mul(o.inv()) }
    fn sqrt(self) -> J { let w = self.v.sqrt(); self.map(w, I::p(0.5).div(w)) }
    fn ln(self) -> J { self.map(ln(self.v), self.v.inv()) }
    fn atan(self) -> J { self.map(atan(self.v), I::p(1.0).add(self.v.mul(self.v)).inv()) }
    fn k(self, c: f64) -> J { self.map(self.v.mul(I::p(c)), I::p(c)) }
}
#[derive(Clone, Copy)]
enum Law { Log(f64), Aff }
fn f_j(l: Law, k: f64, x: J) -> J { match l { Law::Log(e) => { let u = x.sub(J::c(I::p(e))); let u = if u.v.a > 0.0 { u } else { u.neg() }; u.ln().k(-k) } Law::Aff => x.k(-k) } }
fn f_f(l: Law, k: f64, x: f64) -> f64 { match l { Law::Log(e) => -k * (x - e).abs().ln(), Law::Aff => -k * x } }
fn inv_f(l: Law, k: f64, near: f64, a: f64) -> f64 { match l { Law::Log(e) => e + (near - e).signum() * (-a / k).exp(), Law::Aff => -a / k } }
// omega_j(x) of the lemma on squares with given distances, turns
fn om_f(x: [f64; 4]) -> Option<[f64; 4]> {
    let s = 0.5 * (x[0] + x[2]); let pr = 0.25 * (x[0] - x[2]); let pi_ = 0.25 * (x[1] - x[3]);
    let di = s * s - 4.0 * (pr * pr + pi_ * pi_); if di <= 0.0 || s <= 0.0 { return None; }
    let d = 0.5 * (s + di.sqrt()); let (q, r) = (pr / d, pi_ / d);
    let t = 2.0 * PI;
    Some([(r / (1.0 + q)).atan() / t, (-q / (1.0 + r)).atan() / t, (-r / (1.0 - q)).atan() / t, (q / (1.0 - r)).atan() / t])
}
fn om_j(x: [J; 4]) -> [J; 4] {
    let s = x[0].add(x[2]).k(0.5); let pr = x[0].sub(x[2]).k(0.25); let pi_ = x[1].sub(x[3]).k(0.25);
    let di = s.mul(s).sub(pr.mul(pr).add(pi_.mul(pi_)).k(4.0));
    let d = s.add(di.sqrt()).k(0.5); let q = pr.div(d); let r = pi_.div(d); let one = J::c(I::p(1.0));
    let t = J::c(pi().mul(I::p(2.0)));
    [r.div(one.add(q)).atan().div(t), q.neg().div(one.add(r)).atan().div(t), r.neg().div(one.sub(q)).atan().div(t), q.div(one.sub(r)).atan().div(t)]
}
// F = (f(x_j)-f(x0) - n_j - tau (j/4 + om_j - om_0)), j=1,2,3, x2 = x1+x3-x0
fn big_f(l: Law, k: f64, tau: f64, n: [f64; 3], y: [I; 3]) -> [J; 3] {
    let x0 = J::var(y[0], 0); let x1 = J::var(y[1], 1); let x3 = J::var(y[2], 2); let x2 = x1.add(x3).sub(x0);
    let x = [x0, x1, x2, x3]; let om = om_j(x); let f0 = f_j(l, k, x0);
    let g = |j: usize| f_j(l, k, x[j]).sub(f0).sub(J::c(I::p(n[j - 1]))).sub(om[j].sub(om[0]).add(J::c(I::p(j as f64 / 4.0))).k(tau));
    [g(1), g(2), g(3)]
}
fn inv3(m: [[f64; 3]; 3]) -> Option<[[f64; 3]; 3]> {
    let c = |a: usize, b: usize, r: usize, s: usize| m[a][r] * m[b][s] - m[a][s] * m[b][r];
    let det = m[0][0] * c(1, 2, 1, 2) - m[0][1] * c(1, 2, 0, 2) + m[0][2] * c(1, 2, 0, 1);
    if det == 0.0 || !det.is_finite() { return None; }
    Some([[c(1, 2, 1, 2) / det, -c(0, 2, 1, 2) / det, c(0, 1, 1, 2) / det],
          [-c(1, 2, 0, 2) / det, c(0, 2, 0, 2) / det, -c(0, 1, 0, 2) / det],
          [c(1, 2, 0, 1) / det, -c(0, 2, 0, 1) / det, c(0, 1, 0, 1) / det]])
}
// Some(true): unique zero certified near y; Some(false): no zero in the box; None: undecided
fn krawczyk(l: Law, k: f64, tau: f64, n: [f64; 3], mut y: [f64; 3], rng: (f64, f64)) -> (Option<bool>, [f64; 3], f64) {
    let mid = |i: I| 0.5 * (i.a + i.b);
    for _ in 0..4 {
        let fm = big_f(l, k, tau, n, [I::p(y[0]), I::p(y[1]), I::p(y[2])]);
        let jm = [0, 1, 2].map(|r| fm[r].d.map(mid));
        let Some(yy) = inv3(jm) else { return (None, y, 0.0) };
        for r in 0..3 { y[r] -= (0..3).map(|c| yy[r][c] * mid(fm[c].v)).sum::<f64>(); }
        if y.iter().any(|v| *v < rng.0 || *v > rng.1) { return (None, y, 0.0); }
    }
    let fm = big_f(l, k, tau, n, [I::p(y[0]), I::p(y[1]), I::p(y[2])]);
    let jm = [0, 1, 2].map(|r| fm[r].d.map(mid));
    let Some(yy) = inv3(jm) else { return (None, y, 0.0) };
    for rad in [1e-11, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6] {
        let bx = y.map(|v| I { a: dn(v - rad), b: up(v + rad) });
        let fx = big_f(l, k, tau, n, bx);
        if fx.iter().any(|j| j.v.a > 0.0 || j.v.b < 0.0) { return (Some(false), y, rad); }
        let mut ok = true;
        for r in 0..3 {
            let mut c = I::p(y[r]);
            for q in 0..3 { c = c.sub(I::p(yy[r][q]).mul(fm[q].v)); }
            for q in 0..3 {
                let mut e = I::p(if r == q { 1.0 } else { 0.0 });
                for h in 0..3 { e = e.sub(I::p(yy[r][h]).mul(fx[h].d[q])); }
                c = c.add(e.mul(bx[q].sub(I::p(y[q]))));
            }
            if !(c.a > bx[r].a && c.b < bx[r].b) { ok = false; }
        }
        if ok { return (Some(true), y, rad); }
    }
    (None, y, 0.0)
}
// levels for given x0, n1, n3: returns x and the real number N2
fn solve(l: Law, k: f64, tau: f64, x0: f64, n1: f64, n3: f64) -> Option<([f64; 4], f64)> {
    let f0 = f_f(l, k, x0); let mut om = [0.0; 4]; let mut x = [x0; 4];
    for _ in 0..60 {
        x[1] = inv_f(l, k, x0, f0 + n1 + tau * (0.25 + om[1] - om[0]));
        x[3] = inv_f(l, k, x0, f0 + n3 + tau * (0.75 + om[3] - om[0]));
        x[2] = x[1] + x[3] - x[0];
        if let Law::Log(e) = l { if (x[2] - e) * (x0 - e) <= 0.0 { return None; } }
        let o = om_f(x)?; let dlt: f64 = (0..4).map(|i| (o[i] - om[i]).abs()).sum(); om = o; if dlt < 1e-15 { break; }
    }
    Some((x, f_f(l, k, x[2]) - f0 - tau * (0.5 + om[2] - om[0])))
}
#[derive(Clone, Copy)]
struct Sq { x: [f64; 4], tau: f64, n: [f64; 3] }
/// certified squares on the law l in the annulus r; (squares, proposals, undecided)
fn squares(l: Law, k: f64, r: (f64, f64), grid: usize) -> (Vec<Sq>, usize, usize) {
    let turns = (f_f(l, k, r.0) - f_f(l, k, r.1)).abs().ceil() as i64 + 1;
    let ins = |x: &[f64; 4]| x.iter().all(|v| *v >= r.0 && *v <= r.1);
    let sorted = |x: &[f64; 4]| { let mut z = *x; z.sort_by(|a, b| a.partial_cmp(b).unwrap()); z };
    let mut found: Vec<Sq> = vec![]; let (mut prop, mut und) = (0, 0);
    for tau in [1.0, -1.0] { for n1 in -turns..=turns { for n3 in -turns..=turns {
        let (n1, n3) = (n1 as f64, n3 as f64);
        let mut last: Option<(f64, f64)> = None;
        for g in 0..=grid {
            let x0 = r.0 + (r.1 - r.0) * g as f64 / grid as f64;
            let cur = solve(l, k, tau, x0, n1, n3).filter(|s| ins(&s.0)).map(|s| (x0, s.1));
            if let (Some(p), Some(c)) = (last, cur) { if p.1.floor() != c.1.floor() {
                let n2 = p.1.max(c.1).floor(); prop += 1;
                let (mut a, mut b) = (p, c);
                for _ in 0..60 { let m = 0.5 * (a.0 + b.0); if let Some(s) = solve(l, k, tau, m, n1, n3) { if (s.1 - n2 > 0.0) == (a.1 - n2 > 0.0) { a = (m, s.1) } else { b = (m, s.1) } } }
                if let Some(s) = solve(l, k, tau, a.0, n1, n3) {
                    match krawczyk(l, k, tau, [n1, n2, n3], [s.0[0], s.0[1], s.0[3]], r) {
                        (Some(true), y, rad) => {
                            let x = [y[0], y[1], y[1] + y[2] - y[0], y[2]];
                            // the whole box, and the fourth level, lie in the annulus
                            assert!(x.iter().all(|v| *v - 4.0 * rad > r.0 && *v + 4.0 * rad < r.1));
                            let z = sorted(&x);
                            if !found.iter().any(|w| { let w = sorted(&w.x); (0..4).all(|i| (w[i] - z[i]).abs() < 1e-7) }) { found.push(Sq { x, tau, n: [n1, n2, n3] }); }
                        }
                        _ => und += 1,
                    }
                }
            } }
            last = cur;
        }
    } } }
    (found, prop, und)
}
fn validation() {
    println!("VALIDATION");
    assert!(ln_pt(2.0).has(0.6931471805599453) && ln_pt(2.0).b - ln_pt(2.0).a < 1e-14);
    assert!(atan_pt(1.0).has(PI / 4.0) && atan_pt(1.0).b - atan_pt(1.0).a < 1e-14);
    println!("  ln 2, atan 1: enclosures ok, widths < 1e-14");
    let (mr, mi) = (I::p(0.1), I::p(0.07)); let one = I::p(1.0);
    let z = [(mr.add(one), mi), (mr, mi.add(one)), (mr.sub(one), mi), (mr, mi.sub(one))];
    let x = z.map(|(a, b)| J::c(a.mul(a).add(b.mul(b)))); let om = om_j(x); let tp = pi().mul(I::p(2.0));
    let arg = [atan(z[0].1.div(z[0].0)), atan(z[1].0.neg().div(z[1].1)), atan(z[2].1.div(z[2].0)), atan(z[3].0.neg().div(z[3].1))];
    for k in 0..4 { let a = arg[k].div(tp); let o = om[k].v; assert!(a.a <= o.b && o.a <= a.b && o.b - o.a < 1e-13); }
    println!("  omega_k agrees with an explicit square (m = 0.1+0.07i, d = 1)");
    for k in [29.2, 82.8, 167.6] { let c = squares(Law::Aff, k, (1.2, 1.4), 40); assert!(c.0.is_empty() && c.1 == 0); }
    println!("  negative case: r^2 = a - b theta (no square, known): nothing proposed, k = 29.2, 82.8, 167.6");
    let (sx, n2) = solve(Law::Log(1.0), 20.7, 1.0, 1.5, 3.0, 5.0).unwrap();
    let bx = [sx[0], sx[1], sx[3]].map(|v| I { a: v - 1e-8, b: v + 1e-8 });
    let fx = big_f(Law::Log(1.0), 20.7, 1.0, [3.0, n2.floor(), 5.0], bx);
    assert!(fx[1].v.a > 0.0 || fx[1].v.b < 0.0);
    println!("  negative case: three right corners, fourth one off: refused");
}
type P = (f64, f64);
/// points of the spiral r^2 = x(theta), theta in turns from t0 to t1
fn spiral(x: &dyn Fn(f64) -> f64, t0: f64, t1: f64, per: f64, sc: f64) -> Vec<P> {
    let n = ((t1 - t0).abs() * per).ceil() as usize;
    (0..=n).map(|i| { let t = t0 + (t1 - t0) * i as f64 / n as f64; let r = sc * x(t).sqrt(); (r * (2.0 * PI * t).cos(), r * (2.0 * PI * t).sin()) }).collect()
}
fn tikz_path(v: &[P]) -> String {
    let mut s = String::new();
    for (i, p) in v.iter().enumerate() { if i > 0 { s.push_str("--"); } write!(s, "({:.3},{:.3})", p.0, p.1).unwrap(); if i % 9 == 8 { s.push('\n'); } }
    s
}
fn main() {
    let out = std::env::args().nth(1).expect("output directory");
    validation();
    println!("SQUARES on f = -k ln|x-e|, x in [X1,X2]: certified, proposals, undecided");
    for (e, r, ks, g) in [(1.0, (1.1, 1.9), vec![10.3, 20.7, 41.1], 24), (-1.0, (1.05, 2.5), vec![400.9], 24), (1.0, (0.08, 0.95), vec![2.5], 60)] {
        for k in ks {
            let c = squares(Law::Log(e), k, r, g);
            println!("  e = {:4.1}, [{:.2},{:.2}], k = {:6.1}, {:5.1} turns: {} certified, {} proposals, {} undecided", e, r.0, r.1, k, (f_f(Law::Log(e), k, r.0) - f_f(Law::Log(e), k, r.1)).abs(), c.0.len(), c.1, c.2);
        }
    }
    let (x1, x2, k) = (0.08, 0.95, 2.5);
    let (l, all) = (Law::Log(1.0), squares(Law::Log(1.0), 2.5, (0.08, 0.95), 60).0);
    // the vertices from the certified levels; checked to be a square to 1e-6
    let vert = |s: &Sq| -> [P; 4] { let z = s.x.map(|x| { let a = 2.0 * PI * f_f(l, k, x); (x.sqrt() * a.cos(), x.sqrt() * a.sin()) });
        let e = (z[1].0 - z[0].0, z[1].1 - z[0].1); let g = (z[2].0 - z[1].0, z[2].1 - z[1].1);
        assert!((g.0 + s.tau * e.1).abs() < 1e-6 && (g.1 - s.tau * e.0).abs() < 1e-6); z };
    for (i, s) in all.iter().enumerate() { let z = vert(s); println!("  square {:2}: levels {:?} n {:?} side {:.4}", i, s.x, s.n, ((z[1].0 - z[0].0).powi(2) + (z[1].1 - z[0].1).powi(2)).sqrt()); }
    let pick: Vec<usize> = std::env::args().skip(2).map(|a| a.parse().unwrap()).collect();
    let pick = if pick.is_empty() { vec![0, 1] } else { pick };
    let turns = f_f(l, k, x2) - f_f(l, k, x1);
    let (f1, f2) = (f_f(l, k, x1), f_f(l, k, x2));
    let lin = |t: f64| x1 + (x2 - x1) * (t - f1) / (f2 - f1);
    let lg = |t: f64| x1 * (x2 / x1).powf((t - f1) / (f2 - f1));
    let law = |t: f64| 1.0 - (-t / k).exp();
    println!("  figure 1: {:.2} turns in each spiral, 2/25 <= r^2 <= 19/20", turns);
    let laws: [&dyn Fn(f64) -> f64; 3] = [&lin, &lg, &law];
    let (sc, dx) = (2.05, 5.0); let cols = [("discC", "#2A7DE1"), ("sqC", "#D1342F")]; let _ = cols;
    let mut t = String::from("\\begin{tikzpicture}[line join=round]\n");
    let (ss, sdx) = (150.0, 330.0);
    let mut svg = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 1000 372\" font-family=\"Georgia, 'Times New Roman', serif\"><rect width=\"1000\" height=\"372\" fill=\"#fff\"/>\n");
    for (i, x) in laws.iter().enumerate() {
        writeln!(t, "\\begin{{scope}}[xshift={:.2}cm]", dx * i as f64).unwrap();
        if i == 2 { writeln!(t, "\\draw[discC,densely dashed] (0,0) circle ({:.3});", sc).unwrap(); }
        writeln!(t, "\\draw[line width=.4pt] {};\n\\fill (0,0) circle (1pt);", tikz_path(&spiral(x, f1, f2, 40.0, sc))).unwrap();
        let (cx, cy) = (170.0 + sdx * i as f64, 165.0);
        if i == 2 { writeln!(svg, "<circle cx=\"{}\" cy=\"{}\" r=\"{}\" fill=\"none\" stroke=\"#2A7DE1\" stroke-dasharray=\"5 4\"/>", cx, cy, ss).unwrap(); }
        let pts: String = spiral(x, f1, f2, 60.0, ss).iter().map(|p| format!("{:.1},{:.1} ", cx + p.0, cy - p.1)).collect();
        writeln!(svg, "<polyline fill=\"none\" stroke=\"#000\" stroke-width=\"1.1\" stroke-linejoin=\"round\" points=\"{}\"/>\n<circle cx=\"{}\" cy=\"{}\" r=\"2\"/>", pts.trim_end(), cx, cy).unwrap();
        if i == 2 { for &q in &pick {
            let z = vert(&all[q]);
            writeln!(t, "\\filldraw[sqC,fill opacity=.10,line width=1pt] {}--cycle;", z.iter().map(|p| format!("({:.4},{:.4})", sc * p.0, sc * p.1)).collect::<Vec<_>>().join("--")).unwrap();
            for p in z { writeln!(t, "\\fill[sqC] ({:.4},{:.4}) circle (1.6pt);", sc * p.0, sc * p.1).unwrap(); }
            writeln!(svg, "<polygon points=\"{}\" fill=\"#D1342F\" fill-opacity=\"0.10\" stroke=\"#D1342F\" stroke-width=\"2.2\"/>", z.iter().map(|p| format!("{:.2},{:.2}", cx + ss * p.0, cy - ss * p.1)).collect::<Vec<_>>().join(" ")).unwrap();
            for p in z { writeln!(svg, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"3.4\" fill=\"#D1342F\"/>", cx + ss * p.0, cy - ss * p.1).unwrap(); }
        } }
        let lab = ["$r^2=\\alpha-\\beta\\theta$", "$\\log r=\\alpha-\\beta\\theta$", "$\\log(1-r^2)=\\alpha-\\beta\\theta$"][i];
        let ht = ["r² = α − βθ", "log r = α − βθ", "log(1 − r²) = α − βθ"][i];
        writeln!(t, "\\node at (0,-2.42) {{\\small {}}};\n\\end{{scope}}", lab).unwrap();
        writeln!(svg, "<text x=\"{}\" y=\"350\" text-anchor=\"middle\" font-size=\"20\">{}</text>", cx, ht).unwrap();
    }
    t.push_str("\\end{tikzpicture}\n"); svg.push_str("</svg>\n");
    std::fs::write(format!("{out}/fig_three.tex"), t).unwrap();
    std::fs::write(format!("{out}/readme-figure.svg"), svg).unwrap();
    // Figure 2, left: an arc that winds outwards as far as the circle r = 1 and then unwinds, 3.5 turns and 4.5 turns
    let sc = 1.75;
    let inn = |t: f64| 1.0 - 0.62 * (3.5 - t) / 3.5; let ou = |t: f64| 1.0 + 0.9 * (3.5 - t) / 4.5;
    let mut v = spiral(&inn, 0.0, 3.5, 40.0, sc); let w = spiral(&ou, 3.5, -1.0, 40.0, sc);
    let mut t = format!("\\draw[discC,densely dashed] (0,0) circle ({:.3});\n\\draw[line width=.6pt] {};\n", sc, tikz_path(&v));
    writeln!(t, "\\draw[line width=.6pt,sqC] {};\n\\fill (0,0) circle (1pt);", tikz_path(&w)).unwrap(); v.clear();
    std::fs::write(format!("{out}/fig_fold.tex"), t).unwrap();
}
