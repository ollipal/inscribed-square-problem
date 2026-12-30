//! ribbon33: certified count of ALL inscribed squares of smooth ribbons in a thin round ring.
//!
//! CURVE. Strands |z|^2 = 1 + F_l(t), arg z = 2 pi t (t in turns), F_l(t) = c1 t + c2 t^2/2 + E t/(1 + t/tau) + (e0 + e1 t + e2 t^2/2)_l, t in [lo_l, hi_l];
//! a ribbon has the legs F_0 = f - 1 and F_1 = f - 1 - b, joined at t = 0 by a cap (1: radial segment, 2: round).
//! METHOD (no polygon, no sampling). A square is P_j = c + i^j h.  With B = max(|c|,|h|), S = min(|c|,|h|):
//!   |P_j|^2 = B^2 + S^2 + 2 B v_j.x, arg P_j = gamma (+ j/4 turn for kind L) + atan(v_j.y/(B + v_j.x)), v_j = (x,y) turned by j quarter turns (+ kind S, - kind L), |(x,y)| = S.
//!   Kind S: |h| < |c| (small squares); kind L: |c| < |h| (squares round the hole).  B S <= w sqrt(2)/4, w = range of the levels, so S/B = O(w): nothing lies between the kinds.
//!   For a choice of strands (leg, turn number) of the 4 corners and given gamma, three of the four level equations fix (B,x,y) by a contraction; what is left is ONE equation
//!   G(gamma) = p0 - p1 + p2 - p3 = 0 (British flag relation).  G and G' are enclosed by interval arithmetic; roots are isolated (sign change + G' without zero) or excluded.
//!   A corner on the cap: the place on the cap is the parameter instead of gamma.  Two corners on a radial cap are excluded by a lemma whose hypotheses are checked (cap_lemma).
//!   Each square is counted once: x > 0, y >= 0 (kind S), gamma in [0, 1/4) turn (kind L), cap corner = corner 0.
//! Interval arithmetic: f64 round-to-nearest, widened by next_down/next_up; atan by Taylor with remainder.  Undecided places are reported, never guessed.
use std::ops::{Add, Div, Mul, Neg, Sub};
#[derive(Clone, Copy, Debug)]
struct I { lo: f64, hi: f64 }
fn iv(lo: f64, hi: f64) -> I { assert!(lo <= hi && lo.is_finite() && hi.is_finite(), "interval failure {lo} {hi}"); I { lo, hi } }
fn pt(x: f64) -> I { iv(x, x) }
fn wd(lo: f64, hi: f64) -> I { iv(lo.next_down(), hi.next_up()) }
impl Add for I { type Output = I; fn add(self, o: I) -> I { wd(self.lo + o.lo, self.hi + o.hi) } }
impl Sub for I { type Output = I; fn sub(self, o: I) -> I { wd(self.lo - o.hi, self.hi - o.lo) } }
impl Neg for I { type Output = I; fn neg(self) -> I { I { lo: -self.hi, hi: -self.lo } } }
impl Mul for I { type Output = I; fn mul(self, o: I) -> I { let (a, b, c, d) = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi); wd(a.min(b).min(c.min(d)), a.max(b).max(c.max(d))) } }
impl Div for I { type Output = I; fn div(self, o: I) -> I { assert!(o.lo > 0.0 || o.hi < 0.0, "division by an interval with 0"); let (a, b, c, d) = (self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi); wd(a.min(b).min(c.min(d)), a.max(b).max(c.max(d))) } }
impl I {
    fn s(self, k: f64) -> I { self * pt(k) }
    fn sq(self) -> I { let (a, b) = (self.lo * self.lo, self.hi * self.hi); let lo = if self.lo <= 0.0 && self.hi >= 0.0 { 0.0 } else { a.min(b).next_down().max(0.0) }; iv(lo, a.max(b).next_up()) }
    fn sqrt(self) -> I { assert!(self.lo >= 0.0); iv(self.lo.sqrt().next_down().max(0.0), self.hi.sqrt().next_up()) }
    fn mid(self) -> f64 { 0.5 * self.lo + 0.5 * self.hi }
    fn w(self) -> f64 { self.hi - self.lo }
    fn mag(self) -> f64 { self.lo.abs().max(self.hi.abs()) }
    fn cap(self, o: I) -> I { let (l, h) = (self.lo.max(o.lo), self.hi.min(o.hi)); assert!(l <= h, "empty intersection: a proved enclosure failed"); I { lo: l, hi: h } }
    fn hull(self, o: I) -> I { I { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) } }
    fn sgn(self) -> i32 { if self.lo > 0.0 { 1 } else if self.hi < 0.0 { -1 } else { 0 } }
    /// atan for |z| <= 1/2: Taylor, |remainder| <= first omitted term (alternating, decreasing)
    fn atan(self) -> I { I { lo: atan1(self.lo).lo, hi: atan1(self.hi).hi } }
}
fn atan1(z: f64) -> I {
    assert!(z.abs() <= 0.5); let (x, x2) = (pt(z), pt(z).sq()); let mut s = x; let mut p = x; let mut n = 1.0;
    loop { p = -(p * x2); n += 2.0; let t = p / pt(n); if t.mag() < 1e-19 * z.abs() || t.mag() < 1e-300 { let m = t.mag(); return s + iv(-m, m); } s = s + t; }
}
fn inv2pi() -> I { pt(1.0) / iv(std::f64::consts::PI, std::f64::consts::PI.next_up()).s(2.0) }

#[derive(Clone, Debug)]
struct Leg { e: [f64; 3], lo: f64, hi: f64 }
#[derive(Clone, Debug)]
struct Curve { c1: f64, c2: f64, ee: f64, tau: f64, legs: Vec<Leg>, cap: u8, b0: f64 }
impl Curve {
    fn ribbon(d: f64, phi: f64, b: [f64; 3], cap: u8, t: f64) -> Curve { Curve { c1: d, c2: -phi, ee: 0.0, tau: 1.0, legs: vec![Leg { e: [0.0; 3], lo: 0.0, hi: t }, Leg { e: [-b[0], -b[1], -b[2]], lo: 0.0, hi: t }], cap, b0: b[0] } }
    fn at(&self, l: usize, t: I) -> I { let e = &self.legs[l].e; let mut r = t * (pt(self.c1) + pt(e[1])) + t.sq() * (pt(self.c2) + pt(e[2])).s(0.5) + pt(e[0]); if self.ee != 0.0 { r = r + pt(self.ee) * t / (pt(1.0) + t / pt(self.tau)) } r }
    fn d1(&self, l: usize, t: I) -> I { let e = &self.legs[l].e; let mut r = t * (pt(self.c2) + pt(e[2])) + pt(self.c1) + pt(e[1]); if self.ee != 0.0 { r = r + self.h1(t) } r }
    /// F(t + s) - F(t), exact formula (no Taylor remainder)
    fn inc(&self, l: usize, t: I, s: I) -> I { let e = &self.legs[l].e; let k = pt(self.c2) + pt(e[2]); let mut r = (t * k + pt(self.c1) + pt(e[1])) * s + (k * s.sq()).s(0.5); if self.ee != 0.0 { let q = pt(self.tau); r = r + pt(self.ee) * s / ((pt(1.0) + t / q) * (pt(1.0) + (t + s) / q)) } r }
    fn h1(&self, t: I) -> I { pt(self.ee) / (pt(1.0) + t / pt(self.tau)).sq() }
    fn d2(&self, l: usize, t: I) -> I { let mut r = pt(self.c2) + pt(self.legs[l].e[2]); if self.ee != 0.0 { let q = pt(1.0) + t / pt(self.tau); r = r - pt(self.ee).s(2.0) / pt(self.tau) / (q * q.sq()) } r }
    fn f(&self, l: usize, t: f64) -> f64 { let e = &self.legs[l].e; (self.c1 + e[1]) * t + 0.5 * (self.c2 + e[2]) * t * t + e[0] + self.ee * t / (1.0 + t / self.tau) }
    /// place q in [0,1] on the cap (0: outer leg): level, its derivative, angle in turns, its derivative
    fn capat(&self, q: I) -> (I, I, I, I) {
        let b = pt(self.b0);
        if self.cap == 1 { return (-(b * q), -b, pt(0.0), pt(0.0)) }
        let v = pt(1.0) - q.s(2.0); let v2 = v.sq(); let d = pt(1.0) + v2; let k = b.s(0.25) * inv2pi(); // half circle of radius b0/4 in the plane, to first order in b0
        // level = half circle + slope * angle, the slope going from F_0'(0) at the outer end to F_1'(0) at the inner end: the cap meets both legs without a corner
        let (om, dom) = (b.s(0.0) + (pt(1.0) - v.s(2.0) / d).s(0.5), ((pt(1.0) - v2) / d.sq()).s(2.0)); let (ka, dka) = (-(k * (pt(1.0) - v2) / d), -(k * v / d.sq()).s(8.0)); let (s0, s1) = (self.d1(0, pt(0.0)), self.d1(1, pt(0.0))); let sl = s0 + (s1 - s0) * om;
        (b * v / d - b.s(0.5) + sl * ka, -(b * (pt(1.0) - v2) / d.sq()).s(2.0) + sl * dka + (s1 - s0) * dom * ka, ka, dka)
    }
    fn ranges(&self) -> (f64, f64, f64, f64) { // level range w, max |F'|, spread of F', min level; over the strands with a margin (interval subdivision)
        let (mut a, mut b, mut c, mut d) = (f64::MAX, f64::MIN, f64::MAX, f64::MIN);
        for l in 0..self.legs.len() { let g = &self.legs[l]; let (lo, hi) = (g.lo - 0.1, g.hi + 1.0); let n = (4.0 * (hi - lo)).ceil() as usize;
            for i in 0..n { let t = iv(lo + (hi - lo) * i as f64 / n as f64, (lo + (hi - lo) * (i + 1) as f64 / n as f64).next_up()); let (p, q) = (self.at(l, t), self.d1(l, t)); if t.lo <= g.hi + 0.1 { a = a.min(p.lo); b = b.max(p.hi); } c = c.min(q.lo); d = d.max(q.hi); } }
        (b - a, c.abs().max(d.abs()), d - c, a)
    }
}
const SG: [f64; 4] = [1.0, -1.0, 1.0, -1.0];
type Tup = [(u8, i32); 4];
struct Ctx<'a> { c: &'a Curve, u: f64, k: f64, fp: f64, df: f64, i2: I }
#[derive(Clone, Copy)]
struct Ev { g: I, dg: I, x: I, y: I, t: [I; 4], b: I }
impl<'a> Ctx<'a> {
    fn new(c: &'a Curve) -> Self {
        let (w, fp, df, mn) = c.ranges(); assert!(w <= 0.45 && fp <= 0.45 && mn > -0.2, "ring too wide for the a-priori bounds: w {w} F' {fp} min {mn}");
        // B S <= w sqrt2/4, B^2 >= 0.9 M, M >= 1 + mn => S/B <= 0.3536 w/(0.9 (1+mn)); u = |arg shift|/2pi <= 1.05 (S/B)/2pi
        let u = 1.05 * 0.3536 * w / (0.9 * (1.0 + mn)) / 6.283; let k = 0.2 * (2.0 * fp + c.b0) / (1.0 - 0.4 * fp); Ctx { c, u, k, fp, df, i2: inv2pi() } }
    /// enclosures over all g in the interval (kind S: l = false).  With cap: g = place on the cap of corner 0.
    fn ev(&self, l: bool, tp: &Tup, cap: bool, g: I) -> Ev {
        let c = self.c; let off = |j: usize| tp[j].1 as f64 + if l { 0.25 * j as f64 } else { 0.0 }; let z = pt(0.0);
        let ta: [I; 4] = std::array::from_fn(|j| if cap { pt(off(j)) } else { g + pt(off(j)) });
        let cp = if cap { Some(c.capat(g)) } else { None };
        let mut u = [iv(-self.u, self.u); 4]; let mut du = [iv(-self.k, self.k); 4];
        let mut s = [z; 4]; let mut ds = [z; 4]; let mut p = [z; 4]; let mut de_ = [z; 4]; let (mut x, mut y, mut b) = (z, z, z); let mut dd = [z; 3]; let mut f1 = [z; 4]; let mut f2 = [z; 4]; let mut old = f64::MAX;
        let a0: [I; 4] = std::array::from_fn(|j| if cap && j == 0 { z } else { c.at(tp[j].0 as usize, ta[j]) }); let a1: [I; 4] = std::array::from_fn(|j| if cap && j == 0 { z } else { c.d1(tp[j].0 as usize, ta[j]) });
        // F(g + o_i) - F(g + o_j), coefficient by coefficient in g, so that the common part cancels exactly also for long g-intervals
        let dif = |i: usize, k: usize| -> I { let (oi, ok) = (off(i), off(k)); let (li, lk) = (&c.legs[tp[i].0 as usize].e, &c.legs[tp[k].0 as usize].e); let w = pt(oi) - pt(ok); let h = pt(0.5 * (oi * oi - ok * ok)); let mut r = pt(c.c1) * w + pt(c.c2) * (g * w + h); if c.ee != 0.0 { let q = pt(c.tau); r = r + pt(c.ee) * w / ((pt(1.0) + ta[i] / q) * (pt(1.0) + ta[k] / q)) }
            if li == lk { r = r + pt(li[1]) * w + pt(li[2]) * (g * w + h) } else { let cf = |e: &[f64; 3], o: f64| (pt(e[0]) + pt(e[1]) * pt(o) + pt(e[2]) * pt(0.5 * o * o), pt(e[1]) + pt(e[2]) * pt(o)); let (a, b) = (cf(li, oi), cf(lk, ok)); r = r + (a.0 - b.0) + g * (a.1 - b.1) + g.sq() * (pt(li[2]) - pt(lk[2])).s(0.5) } r };
        let (d02, d13) = if cap { (z, a0[1] - a0[3]) } else { (dif(0, 2), dif(1, 3)) };
        for _ in 0..16 {
            for j in 0..4 { match &cp { Some(q) => { if j == 0 { p[0] = q.0; continue } s[j] = u[j] - u[0] + q.2; ds[j] = du[j] - du[0] + q.3 } None => { s[j] = u[j]; ds[j] = du[j] } }
                let le = tp[j].0 as usize; let hu = ta[j].hull(ta[j] + s[j]); f2[j] = c.d2(le, hu); f1[j] = a1[j] + f2[j] * s[j]; de_[j] = c.inc(le, ta[j], s[j]); p[j] = a0[j] + de_[j]; }
            let (e, h) = (if cap { p[0] - p[2] } else { d02 + de_[0] - de_[2] }, d13 + de_[1] - de_[3]); let m = pt(1.0) + (p[0] + p[1] + p[2] + p[3]).s(0.25); let q4 = (e.sq() + h.sq()).s(0.25); let r = (m.sq() - q4).sqrt(); let b2 = (m + r).s(0.5); b = b2.sqrt(); let fb = b.s(4.0);
            x = e / fb; y = if l { h / fb } else { -(h / fb) };
            let dp: [I; 4] = std::array::from_fn(|j| match &cp { Some(q) => if j == 0 { q.1 } else { f1[j] * ds[j] }, None => f1[j] * (pt(1.0) + ds[j]) });
            let (de, dh) = (dp[0] - dp[2], dp[1] - dp[3]); let dm = (dp[0] + dp[1] + dp[2] + dp[3]).s(0.25); let dr = (m * dm - (e * de + h * dh).s(0.25)) / r; let db = (dm + dr).s(0.5) / b.s(2.0);
            let dx = de / fb - x * db / b; let dy = if l { dh / fb - y * db / b } else { -(dh / fb) - y * db / b };
            let v = if l { [(x, y), (y, -x), (-x, -y), (-y, x)] } else { [(x, y), (-y, x), (-x, -y), (y, -x)] };
            let dv = if l { [(dx, dy), (dy, -dx), (-dx, -dy), (-dy, dx)] } else { [(dx, dy), (-dy, dx), (-dx, -dy), (dy, -dx)] };
            dd = [dx, dy, db]; let mut tot = 0.0;
            for j in 0..4 { let n = b + v[j].0; let t = v[j].1 / n; u[j] = u[j].cap(t.atan() * self.i2); du[j] = du[j].cap((dv[j].1 - t * (db + dv[j].0)) / n / (pt(1.0) + t.sq()) * self.i2); tot += u[j].w() + du[j].w(); }
            if tot > 0.8 * old { break } old = tot;
        }
        let (mut gg, mut dg) = (z, z);
        if let Some(q) = &cp { gg = q.0; dg = q.1; for j in 1..4 { gg = gg + p[j].s(SG[j]); dg = dg + (f1[j] * ds[j]).s(SG[j]); } }
        else {
            // polynomial part with the integer sums taken exactly (all numbers are small multiples of 1/16): no cancellation error between corners
            let (mut n1, mut n2) = (0.0, 0.0); for j in 0..4 { let o = off(j); n1 += SG[j] * o; n2 += SG[j] * o * o; }
            gg = gg + pt(c.c1) * pt(n1) + pt(c.c2) * (g * pt(n1) + pt(0.5 * n2)); dg = dg + pt(c.c2) * pt(n1);
            for le in 0..c.legs.len() { let e = &c.legs[le].e; if *e == [0.0; 3] { continue } let (mut m0, mut m1, mut m2) = (0.0, 0.0, 0.0); for j in 0..4 { if tp[j].0 as usize == le { let o = off(j); m0 += SG[j]; m1 += SG[j] * o; m2 += SG[j] * o * o; } }
                gg = gg + pt(e[0]) * pt(m0) + pt(e[1]) * (g * pt(m0) + pt(m1)) + pt(e[2]).s(0.5) * (g.sq() * pt(m0) + g * pt(2.0 * m1) + pt(m2)); dg = dg + pt(e[1]) * pt(m0) + pt(e[2]) * (g * pt(m0) + pt(m1)); }
            // shifts u_j: u0 - u1 + u2 - u3 = -(atan(2xy/(B^2 - x^2 + y^2)) + atan(2xy/(B^2 + x^2 - y^2)))/2pi exactly (both kinds), so the common slope c1 + c2 g meets a second order quantity
            let (w, dw) = ((x * y).s(2.0), (x * dd[1] + y * dd[0]).s(2.0)); let (xx, yy, bb) = (x.sq(), y.sq(), b.sq()); let (na, nb) = (bb - xx + yy, bb + xx - yy); let (da, db_) = ((b * dd[2] - x * dd[0] + y * dd[1]).s(2.0), (b * dd[2] + x * dd[0] - y * dd[1]).s(2.0));
            let u4 = -(((w / na).atan() + (w / nb).atan()) * self.i2); let du4 = -(((dw * na - w * da) / (na.sq() + w.sq()) + (dw * nb - w * db_) / (nb.sq() + w.sq())) * self.i2);
            let o0 = off(0); let cs = pt(c.c1) + pt(c.c2) * (g + pt(o0)); gg = gg + cs * u4; dg = dg + cs * du4 + pt(c.c2) * u4;
            for j in 0..4 { let k = SG[j]; let e = &c.legs[tp[j].0 as usize].e; let o = pt(off(j) - o0); gg = gg + (pt(c.c2) * (o * s[j] + s[j].sq().s(0.5)) + pt(e[1]) * s[j] + pt(e[2]) * (ta[j] * s[j] + s[j].sq().s(0.5))).s(k); dg = dg + (pt(c.c2) * (o + s[j]) * du[j] + (pt(e[1]) + pt(e[2]) * (ta[j] + s[j])) * du[j] + pt(e[2]) * s[j]).s(k);
            }
            if c.ee != 0.0 { // the term E t/(1 + t/tau), with the common parts cancelled in the same way: differences E(a) - E(b) = E (a - b)/(q_a q_b), q = 1 + t/tau
                let ta_ = pt(c.tau); let ee = pt(c.ee); let q: [I; 4] = std::array::from_fn(|j| pt(1.0) + ta[j] / ta_); let qs: [I; 4] = std::array::from_fn(|j| pt(1.0) + (ta[j] + s[j]) / ta_);
                let pr = if off(0) == off(1) || off(2) == off(3) { [(0, 1), (2, 3)] } else { [(0, 3), (2, 1)] };
                for (i, k) in pr { if off(i) != off(k) { let w = pt(off(i) - off(k)); gg = gg + ee * w / (q[i] * q[k]); dg = dg - ee * w * (q[i] + q[k]) / (ta_ * q[i].sq() * q[k].sq()); } }
                let h0 = ee / q[0].sq(); gg = gg + h0 * u4; dg = dg + h0 * du4;
                for j in 0..4 { let k = SG[j]; let w = pt(off(j) - o0); let bas = if off(j) == o0 { pt(0.0) } else { -(ee * w * (q[j] + q[0]) / (ta_ * q[j].sq() * q[0].sq())) }; // h1(tau_j) - h1(tau_0)
                    gg = gg + (s[j] * (bas - ee * s[j] / (ta_ * q[j].sq() * qs[j]))).s(k); let sh = -(ee * s[j] * (q[j] + qs[j]) / (ta_ * q[j].sq() * qs[j].sq())); dg = dg + (sh + (bas + sh) * du[j]).s(k); } }

        }
        let t = std::array::from_fn(|j| if cap && j == 0 { g } else { ta[j] + s[j] });
        Ev { g: gg, dg, x, y, t, b }
    }
}
#[derive(Clone, Debug)]
struct Sq { l: bool, cap: bool, tp: Tup, t: [I; 4], side: f64, tmax: I }
impl Sq { fn show(&self) -> String { let nm = |j: usize| if self.cap && j == 0 { format!("cap({:.4})", self.t[0].mid()) } else { format!("{}{:.5}", ["O", "I", "X"][self.tp[j].0 as usize], self.t[j].mid()) };
    format!("{} side {:.5e} corners {} {} {} {}  tmax {:.7}", if self.l { "large" } else { "small" }, self.side, nm(0), nm(1), nm(2), nm(3), self.tmax.mid()) } }
#[derive(Default, Debug, Clone)]
struct Res { sq: Vec<Sq>, und: Vec<(f64, String)>, cand: usize, evals: usize }
impl Res { fn add(&mut self, o: Res) { self.sq.extend(o.sq); self.und.extend(o.und); self.cand += o.cand; self.evals += o.evals; } }
impl<'a> Ctx<'a> {
    /// all roots of G for one choice of strands
    fn solve(&self, l: bool, tp: &Tup, cap: bool, res: &mut Res) {
        let c = self.c; let off = |j: usize| tp[j].1 as f64 + if l { 0.25 * j as f64 } else { 0.0 };
        let (mut lo, mut hi): (f64, f64) = (0.0, if l && !cap { 0.25 } else { 1.0 });
        if !cap { for j in 0..4 { let g = &c.legs[tp[j].0 as usize]; lo = lo.max((g.lo - off(j) - self.u).next_down()); hi = hi.min((g.hi - off(j) + self.u).next_up()); } if lo >= hi { return } }
        res.cand += 1;
        // outside: some corner is certainly beyond its strand, or the square is certainly not in the canonical position
        let out = |e: &Ev| -> bool { for j in 0..4 { if cap && j == 0 { continue } let g = &c.legs[tp[j].0 as usize]; if e.t[j].hi < g.lo || e.t[j].lo > g.hi { return true } } !l && !cap && (e.x.hi <= 0.0 || e.y.hi < 0.0) };
        let mut st = vec![(lo, hi)];
        while let Some((a, b)) = st.pop() {
            res.evals += 2; let j = iv(a, b); let e = self.ev(l, tp, cap, j); if out(&e) { continue }
            let m = j.mid(); let em = self.ev(l, tp, cap, pt(m)); let r = em.g + e.dg * (j - pt(m)); if r.sgn() != 0 { continue }
            let und = |res: &mut Res| { let t = (0..4).filter(|&i| !(cap && i == 0)).map(|i| e.t[i].lo).fold(f64::MIN, f64::max); res.und.push((t, format!("{} {:?} cap {} g [{:.12},{:.12}] G {:?} G' {:?}", if l { "L" } else { "S" }, tp, cap, a, b, em.g, e.dg))) };
            if e.dg.sgn() != 0 {
                let (ga, gb) = (self.ev(l, tp, cap, pt(a)).g.sgn(), self.ev(l, tp, cap, pt(b)).g.sgn()); res.evals += 2;
                if ga * gb > 0 { continue }
                if ga * gb == 0 { let n = pt(m) - em.g / e.dg; if n.hi < a || n.lo > b { continue } if n.w() < 1e-7 { und(res); continue } } // the only possible root lies at an end of the interval: one undecided place
                if ga * gb < 0 {
                    // exactly one root; interval Newton to narrow it
                    let mut k = j; let mut ek = e; for _ in 0..90 { let m = k.mid(); let gm = self.ev(l, tp, cap, pt(m)).g; res.evals += 2; let n = pt(m) - gm / ek.dg; let n = n.cap(k); let poor = n.w() > 0.4 * k.w(); let done = poor && (gm.sgn() == 0 || k.w() < 1e-15); k = if poor && !done { if gm.sgn() == ga { iv(m, k.hi) } else { iv(k.lo, m) } } else { n }; ek = self.ev(l, tp, cap, k); if done { break } }
                    if out(&ek) { continue }
                    let ok = (0..4).all(|i| (cap && i == 0) || { let g = &c.legs[tp[i].0 as usize]; ek.t[i].lo > g.lo && ek.t[i].hi < g.hi }) && (l || cap || (ek.x.lo > 0.0 && ek.y.lo >= 0.0));
                    if !ok { und(res); continue }
                    let sr = ek.x.sq() + ek.y.sq(); let sr = iv(sr.lo.max(0.0), sr.hi).sqrt(); let side = if l { ek.b.mid() } else { sr.mid() } * 2f64.sqrt();
                    let mut tm = pt(-1.0); for i in 0..4 { if !(cap && i == 0) { tm = iv(tm.lo.max(ek.t[i].lo), tm.hi.max(ek.t[i].hi)); } }
                    res.sq.push(Sq { l, cap, tp: *tp, t: ek.t, side, tmax: tm }); continue
                }
            }
            if b - a < 1e-11 { und(res); continue }
            // split at a place where the sign of G is certain, if there is one near the middle
            let mut s = m; for f in [0.4871, 0.5213, 0.4577, 0.5391] { let q = a + (b - a) * f; if self.ev(l, tp, cap, pt(q)).g.sgn() != 0 { s = q; break } } st.push((a, s)); st.push((s, b));
        }
    }
    // Three corners of a small square on one strand are impossible: they contain two perpendicular sides, and all chords of the strand have slope <= F'/(4 pi (1 + min level)) < 1/10.
    /// all squares whose largest turn number m lies in [m0, m1]; part (i, n): only the i-th of n parts of the first strand
    fn census(&self, m0: i32, m1: i32, part: (usize, usize)) -> Res {
        let c = self.c; let mut res = Res::default(); let nl = c.legs.len(); let mut st: Vec<(u8, i32)> = vec![];
        for m in -1..=m1 { for l in 0..nl { let g = &c.legs[l]; if m as f64 + 1.0 + self.u >= g.lo - 1.0 && m as f64 - self.u <= g.hi { st.push((l as u8, m)); } } }
        let n = st.len(); let (u, fp, df) = (self.u, self.fp, self.df); let big = |s: usize| st[s].1 >= m0;
        for l in [false, true] {
            let len = if l { 0.25 } else { 1.0 };
            // class A: no strand m = -1, reference place in the middle; class B: some m = -1, then g lies within u of the right end
            for neg in [false, true] {
                let gr = if neg { len } else { 0.5 * len }; let v = 1e-14 + if neg { 8.6 * fp * u } else { len * df + 4.3 * fp * u }; let sl = 1e-14 + if neg { 4.3 * fp * u } else { 0.5 * len * df + 2.1 * fp * u };
                let lev: Vec<Vec<f64>> = (0..4).map(|j| (0..n).map(|s| c.f(st[s].0 as usize, st[s].1 as f64 + gr + if l { 0.25 * j as f64 } else { 0.0 })).collect()).collect();
                for s0 in 0..n { if s0 % part.1 != part.0 || (!neg && st[s0].1 < 0) { continue }
                    for s2 in 0..n { if !neg && st[s2].1 < 0 { continue } if !l && lev[0][s0] < lev[2][s2] - sl { continue } let a = lev[0][s0] + lev[2][s2];
                        for s1 in 0..n { if !neg && st[s1].1 < 0 { continue } let b = a - lev[1][s1]; let bg = big(s0) || big(s1) || big(s2);
                            for s3 in 0..n { if (b - lev[3][s3]).abs() > v { continue }
                                if !bg && !big(s3) { continue } if !l && lev[3][s3] < lev[1][s1] - sl { continue }
                                let any = st[s0].1 < 0 || st[s1].1 < 0 || st[s2].1 < 0 || st[s3].1 < 0; if any != neg { continue }
                                if !l && three(s0, s1, s2, s3) { continue }
                                self.solve(l, &[st[s0], st[s1], st[s2], st[s3]], false, &mut res); } } } }
            }
            if c.cap != 0 { // corner 0 on the cap, t_j = m_j (+ j/4) + O(u)
                let lev: Vec<Vec<f64>> = (0..4).map(|j| (0..n).map(|s| c.f(st[s].0 as usize, st[s].1 as f64 + if l { 0.25 * j as f64 } else { 0.0 })).collect()).collect();
                let v = 1e-14 + 0.5 * c.b0 * 1.0001 + 4.4 * fp * (2.0 * u + 0.05 * c.b0);
                for s2 in 0..n { if s2 % part.1 != part.0 || st[s2].1 < 0 { continue } for s1 in 0..n { if st[s1].1 < 0 { continue } for s3 in 0..n { if st[s3].1 < 0 { continue }
                    if !(big(s1) || big(s2) || big(s3)) { continue } if !l && s1 == s2 && s2 == s3 { continue } if (-0.5 * c.b0 + lev[2][s2] - lev[1][s1] - lev[3][s3]).abs() > v { continue }
                    self.solve(l, &[(0, 0), st[s1], st[s2], st[s3]], true, &mut res); } } } }
        }
        res
    }
}
/// Two corners on a radial cap, small square of side a <= b0/2 (1.02 for the change from level to radius).  Diagonal: the other corners lie at the angles +-u at one level strictly inside
/// the levels of the cap; adjacent: at one side, levels r^2 + a^2.  Excluded if (i) the first turn seen from behind the tip lies above both (F_1(1 - 2u) > b0^2), and
/// (ii) on the outer leg F_0(t) > a^2 for t >= a/(2 pi 1.01), a <= 0.51 b0: enough f' > 0.51 b0 * 2 pi * 1.01 near 0.  (Then no corner next to the upper cap corner lies on a leg.)
/// In the diagonal case the corner behind the tip already has no strand: (i).
fn cap_lemma(c: &Curve, u: f64) -> bool { if c.cap != 1 { return false } let b = c.b0; let i = c.legs[1].hi < 1.0 - 2.0 * u || c.at(1, iv(1.0 - 2.0 * u, 1.0)).lo > b * b; let s = iv(0.0, 0.2 * b); i && b < 0.07 && c.d1(0, s).lo > 0.51 * b * 6.3 * 1.01 }
/// embedded: f' > 0 on both legs, b > 0, next turn of the inner leg above the outer leg; interval subdivision; None = not proved
fn embedded(c: &Curve, t1: f64) -> bool {
    let chk = |lo: f64, hi: f64, f: &dyn Fn(I) -> I| -> bool { if hi <= lo { return true } let mut st = vec![(lo, hi)]; let mut n = 0; while let Some((a, b)) = st.pop() { n += 1; if n > 200000 { return false } let r = f(iv(a, b)); if r.lo > 0.0 { continue } if r.hi <= 0.0 || b - a < 1e-9 { return false } let m = 0.5 * (a + b); st.push((a, m)); st.push((m, b)); } true };
    let e = c.legs[1].e; let b = |t: I| -(pt(e[0]) + t * pt(e[1]) + t.sq().s(0.5) * pt(e[2])); // b is taken from its coefficients (no cancellation)
    let gap = |t: I| { let mut r = pt(c.c1) + pt(c.c2) * (t + pt(0.5)); if c.ee != 0.0 { r = r + pt(c.ee) / ((pt(1.0) + t / pt(c.tau)) * (pt(1.0) + (t + pt(1.0)) / pt(c.tau))) } r - b(t + pt(1.0)) }; // f(t+1) - f(t) - b(t+1)
    chk(0.0, t1, &b) && chk(0.0, t1 - 1.0, &gap) && chk(0.0, t1, &|t| c.d1(0, t)) && chk(0.0, t1, &|t| c.d1(1, t))
}
fn par_census(c: &Curve, m1: i32, th: usize) -> Res { let x = Ctx::new(c); let mut r = Res::default(); let n = 4 * th; let k = std::sync::atomic::AtomicUsize::new(0); let v: Vec<Res> = std::thread::scope(|s| { let h: Vec<_> = (0..th).map(|_| s.spawn(|| { let mut r = Res::default(); loop { let i = k.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if i >= n { break r } r.add(x.census(-1, m1, (i, n))); } })).collect(); h.into_iter().map(|h| h.join().unwrap()).collect() }); for a in v { r.add(a) } r.sq.sort_by(|a, b| a.tmax.lo.partial_cmp(&b.tmax.lo).unwrap()); r }
/// longest T: the ribbon with T < lo has no square, with T > hi it has one.  end: "square", "geometry" (stops being embedded), "limit", "undecided"
#[derive(Clone, Debug)]
struct Ts { lo: f64, hi: f64, end: &'static str, first: Option<Sq> }
fn tstar(c0: &Curve, tlim: f64) -> Ts {
    let mut c = c0.clone(); let tg = { let mut t = 0.0; let h = 1.0 / 64.0; while t < tlim && { let b = |t: f64| c.f(0, t) - c.f(1, t); b(t + h) > 0.0 && (t + h < 1.0 || c.f(1, t + h) > c.f(0, t + h - 1.0)) && c.d1(0, pt(t + h)).lo > 0.0 && c.d1(1, pt(t + h)).lo > 0.0 } { t += h; } t }; // floating; checked by embedded() before anything is reported
    if tg <= 0.0 { return Ts { lo: 0.0, hi: 0.0, end: "geometry", first: None } }
    let mut best: Option<Sq> = None; let mut und = f64::MAX; let mut m = 0;
    loop {
        let hi = (m + 2) as f64; for l in &mut c.legs { l.hi = hi; }
        // legs a little beyond the embedded part: the count only needs F' small; stop when the range is left
        let x = Ctx::new(&c); let r = x.census(if m == 0 { -1 } else { m }, m, (0, 1)); for q in r.sq { if best.as_ref().map_or(true, |b| q.tmax.lo < b.tmax.lo) { best = Some(q); } } for q in r.und { und = und.min(q.0); }
        let done = m as f64 + 1.0 - 2.0 * x.u; let bt = best.as_ref().map_or(f64::MAX, |b| b.tmax.lo);
        if bt.min(und) <= done || done >= tg {
            let t = bt.min(und).min(tg); if t == tg { return Ts { lo: tg, hi: tg, end: if tg >= tlim { "limit" } else { "geometry" }, first: best } }
            if und < bt { return Ts { lo: und, hi: bt.min(tg), end: "undecided", first: best } } let b = best.unwrap(); return Ts { lo: b.tmax.lo, hi: b.tmax.hi, end: "square", first: Some(b) } }
        m += 1;
    }
}
// ---------- independent check in floating point (proposes only): Newton from random starts on the four places, with the plain conditions P3 - P0 = i (P1 - P0), P2 = P1 + P3 - P0 ----------
struct Rng(u64);
impl Rng { fn u(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 } fn n(&mut self, n: usize) -> usize { (self.u() * n as f64) as usize } }
fn pos(c: &Curve, l: usize, t: f64) -> [f64; 4] { // point and derivative; l = 9: cap
    let (r2, d2, a, da) = if l == 9 { let q = c.capat(pt(t)); (1.0 + q.0.mid(), q.1.mid(), q.2.mid(), q.3.mid()) } else { (1.0 + c.f(l, t), c.d1(l, pt(t)).mid(), t, 1.0) };
    let tp = 2.0 * std::f64::consts::PI; let r = r2.max(1e-9).sqrt(); let (s, k) = (tp * a.fract()).sin_cos(); let dr = d2 / (2.0 * r); [r * k, r * s, dr * k - r * s * tp * da, dr * s + r * k * tp * da] }
fn newton(c: &Curve, l: &[usize; 4], t: &mut [f64; 4]) -> bool {
    for it in 0..12 { let p: Vec<[f64; 4]> = (0..4).map(|j| pos(c, l[j], t[j])).collect();
        let r = [p[3][0] - p[0][0] + (p[1][1] - p[0][1]), p[3][1] - p[0][1] - (p[1][0] - p[0][0]), p[2][0] - p[1][0] - p[3][0] + p[0][0], p[2][1] - p[1][1] - p[3][1] + p[0][1]];
        let mut m = [[-p[0][2] - p[0][3], p[1][3], 0.0, p[3][2], -r[0]], [-p[0][3] + p[0][2], -p[1][2], 0.0, p[3][3], -r[1]], [p[0][2], -p[1][2], p[2][2], -p[3][2], -r[2]], [p[0][3], -p[1][3], p[2][3], -p[3][3], -r[3]]];
        for i in 0..4 { let k = (i..4).max_by(|&a, &b| m[a][i].abs().partial_cmp(&m[b][i].abs()).unwrap()).unwrap(); m.swap(i, k); if m[i][i].abs() < 1e-14 { return false } for k in 0..4 { if k != i { let f = m[k][i] / m[i][i]; for q in i..5 { m[k][q] -= f * m[i][q]; } } } }
        let mut st = 0.0f64; for i in 0..4 { let d = m[i][4] / m[i][i]; t[i] += d; st = st.max(d.abs()); let (lo, hi) = if l[i] == 9 { (0.0, 1.0) } else { (c.legs[l[i]].lo, c.legs[l[i]].hi) }; let sl = if l[i] == 9 { 20.0 } else { 0.3 }; if t[i] < lo - sl || t[i] > hi + sl { return false } }
        if st < 1e-12 || (it > 5 && st < 1e-9) { return (0..4).all(|i| { let (lo, hi) = if l[i] == 9 { (0.0, 1.0) } else { (c.legs[l[i]].lo, c.legs[l[i]].hi) }; t[i] >= lo && t[i] <= hi }) && r.iter().all(|x| x.abs() < 1e-12) } if it > 6 && st > 1e-2 { return false } }
    false }
type Pts = [[f64; 2]; 4];
fn same(a: &Pts, b: &Pts) -> bool { (0..4).any(|r| (0..4).all(|k| (a[(k + r) % 4][0] - b[k][0]).hypot(a[(k + r) % 4][1] - b[k][1]) < 1e-7)) }
fn float_squares(c: &Curve, starts: usize, seed: u64) -> Vec<Pts> {
    let mut g = Rng(seed); let mut v: Vec<Pts> = vec![]; let hi = c.legs.iter().map(|l| l.hi).fold(0.0, f64::max);
    for _ in 0..starts { let large = g.n(2) == 0; let a = if g.n(2) == 0 { g.u() } else { 0.02 * (g.u() - 0.5) }; let mut l = [0usize; 4]; let mut t = [0f64; 4];
        for j in 0..4 { if c.cap != 0 && g.n(8) == 0 { l[j] = 9; t[j] = g.u(); } else { l[j] = g.n(c.legs.len()); t[j] = a + g.n(hi as usize + 1) as f64 + if large { 0.25 * j as f64 } else { 0.0 }; let q = &c.legs[l[j]]; while t[j] > q.hi { t[j] -= 1.0; } if t[j] < q.lo { t[j] = q.lo } } }
        if !newton(c, &l, &mut t) { continue } let p: Pts = std::array::from_fn(|j| { let q = pos(c, l[j], t[j]); [q[0], q[1]] });
        if (p[0][0] - p[1][0]).hypot(p[0][1] - p[1][1]) < 1e-7 || v.iter().any(|w| same(w, &p)) { continue } v.push(p); }
    v }
fn pts(c: &Curve, s: &Sq) -> Pts { std::array::from_fn(|j| { let q = pos(c, if s.cap && j == 0 { 9 } else { s.tp[j].0 as usize }, s.t[j].mid()); [q[0], q[1]] }) }
fn defect(p: &Pts) -> f64 { (p[3][0] - p[0][0] + p[1][1] - p[0][1]).abs().max((p[3][1] - p[0][1] - p[1][0] + p[0][0]).abs()).max((p[2][0] - p[1][0] - p[3][0] + p[0][0]).abs()).max((p[2][1] - p[1][1] - p[3][1] + p[0][1]).abs()) }
fn fail(s: &str) -> ! { println!("VALIDATION FAILED: {s}"); std::process::exit(1) }
fn gate(name: &str, c: &Curve, m1: i32, th: usize) -> Res { let r = par_census(c, m1, th); println!("  {name}: {} squares ({} small, {} large, {} with a corner on the cap), {} undecided; {} choices of strands examined", r.sq.len(), r.sq.iter().filter(|s| !s.l).count(), r.sq.iter().filter(|s| s.l).count(), r.sq.iter().filter(|s| s.cap).count(), r.und.len(), r.cand); for u in r.und.iter().take(3) { println!("    undecided {}", u.1); } r }
fn validate(th: usize) {
    println!("VALIDATION");
    let leg = |e: [f64; 3], lo: f64, hi: f64| Leg { e, lo, hi }; let plain = |c1: f64, legs: Vec<Leg>| Curve { c1, c2: 0.0, ee: 0.0, tau: 1.0, legs, cap: 0, b0: 0.0 };
    // interval kernel: atan against the identity 4 atan(1/5) - atan(1/239) = pi/4 (Machin)
    let m = pt(0.2).atan(); let m = (pt(1.0) / pt(5.0)).atan().s(4.0) - (pt(1.0) / pt(239.0)).atan(); let q = iv(std::f64::consts::PI, std::f64::consts::PI.next_up()).s(0.25); if m.hi < q.lo || m.lo > q.hi || m.w() > 1e-14 { fail("atan") } println!("  Machin's formula: {:?} meets pi/4", m);
    for (d, t) in [(0.02, 12.5), (0.005, 20.3)] { let r = gate(&format!("(a) one leg r^2 = 1 + Dt, D = {d}, {t} turns (known: 0, print)"), &plain(d, vec![leg([0.0; 3], 0.0, t)]), t as i32 + 1, th); if !r.sq.is_empty() || !r.und.is_empty() { fail("(a)") } }
    let d = 0.015625; let r = gate("(b) Fermat's double spiral, both arms over 10.5 turns, D = 1/64 (known: 0, print)", &plain(d, vec![leg([0.0; 3], 0.0, 10.5), leg([d / 2.0, 0.0, 0.0], 0.0, 10.5)]), 11, th); if !r.sq.is_empty() || !r.und.is_empty() { fail("(b)") }
    let d = 0.01; let c = Curve::ribbon(d, 0.0, [d * d, 0.0, 0.0], 1, 6.0); let r = gate("(c) linear ribbon D = 0.01, b = D^2, 6 turns (first order: >= 1 at the tip)", &c, 6, th); if r.sq.is_empty() || !r.und.is_empty() { fail("(c)") } println!("    first: {}", r.sq[0].show());
    // (d) circle arc |z| = 1 over [0.2, 0.9] turns and a short strand that crosses it k times near angle 0.05: a square with 3 corners on the circle is inscribed in it, so the count is k
    for (k, e) in [(1, [-0.0025, 0.05, 0.0]), (2, [0.05 * 0.0021, -0.005, 0.1]), (0, [0.0025, 0.05, 0.0])] { let r = gate(&format!("(d) circle arc and a strand crossing its circle {k} times (known: {k})"), &plain(0.0, vec![leg([0.0; 3], 0.2, 0.9), leg(e, 0.0, 0.1)]), 1, th); if r.sq.len() != k || !r.und.is_empty() { fail("(d)") } }
    // (d') against the independent floating search: same squares, one to one
    for (nm, c, m1, n) in [("ribbon D = 0.03, b = 0.004 + 0.0008 t, 4.3 turns", Curve::ribbon(0.03, 0.0, [0.004, 0.0008, 0.0], 1, 4.3), 5, 6_000_000), ("ribbon D = 0.02, phi = 0.001, b = 0.011, 3.6 turns", Curve::ribbon(0.02, 0.001, [0.011, 0.0, 0.0], 1, 3.6), 4, 6_000_000), ("ribbon D = 0.03, phi = -0.002, b = 0.012 - 0.001 t, 3.2 turns, wide gaps E = 0.02, tau = 2", { let mut c = Curve::ribbon(0.03, -0.002, [0.012, -0.001, 0.0], 1, 3.2); c.ee = 0.02; c.tau = 2.0; c }, 4, 20_000_000)] {
        let r = gate(&format!("(d') {nm}"), &c, m1, th); let v: Vec<Pts> = std::thread::scope(|s| { let h: Vec<_> = (0..th).map(|i| { let c = &c; s.spawn(move || float_squares(c, n / th, 77 + 1000003 * i as u64)) }).collect(); let mut v: Vec<Pts> = vec![]; for x in h { for p in x.join().unwrap() { if !v.iter().any(|w| same(w, &p)) { v.push(p) } } } v });
        let w: Vec<Pts> = r.sq.iter().map(|s| pts(&c, s)).collect(); let bad = w.iter().filter(|p| defect(p) > 1e-11).count(); let (a, b) = (v.iter().filter(|p| !w.iter().any(|q| same(p, q))).count(), w.iter().filter(|p| !v.iter().any(|q| same(p, q))).count()); let dup = (0..w.len()).filter(|&i| (0..i).any(|j| same(&w[i], &w[j]))).count();
        println!("    independent Newton search: {} squares; not in the census: {a}; census squares not found by it: {b}; census squares counted twice: {dup}; not squares: {bad}", v.len()); for p in v.iter().filter(|p| !w.iter().any(|q| same(p, q))).take(5) { println!("    missing {p:?}") } for (s, p) in r.sq.iter().zip(&w).filter(|(_, p)| !v.iter().any(|q| same(p, q))).take(5) { println!("    only in the census: {} defect {:e}", s.show(), defect(p)) } let near = r.sq.iter().zip(&w).filter(|(s, p)| { if v.iter().any(|q| same(p, q)) { return false } let l: [usize; 4] = std::array::from_fn(|j| if s.cap && j == 0 { 9 } else { s.tp[j].0 as usize }); let mut t: [f64; 4] = std::array::from_fn(|j| s.t[j].mid() + 1e-5 * [1.0, -0.7, 0.4, -0.9][j]); newton(&c, &l, &mut t) && same(p, &std::array::from_fn(|j| { let q = pos(&c, l[j], t[j]); [q[0], q[1]] })) }).count(); println!("    of these, found again by Newton from a place 1e-5 away: {near}"); if a > 0 || b > near || b > 2 || bad > 0 || dup > 0 || !r.und.is_empty() || r.sq.is_empty() { fail("(d')") } }
    // (e) wrong claims must be rejected
    let c = Curve::ribbon(d, 0.0, [d * d, 0.0, 0.0], 1, 6.0); let claim_free = par_census(&c, 6, th).sq.is_empty(); let x = Ctx::new(&c); let e = x.ev(false, &[(0, 2), (0, 1), (0, 0), (0, 2)], false, pt(0.5)); let claim_sq = e.g.sgn() == 0;
    println!("  (e) wrong claim 'the ribbon of (c) has no square': {}; wrong claim 'strands O2 O1 O0 O2 carry a square at gamma = 1/2': {}", if claim_free { "accepted" } else { "rejected" }, if claim_sq { "accepted" } else { "rejected" }); if claim_free || claim_sq { fail("(e)") }
    println!("VALIDATION PASSED"); println!();
}
// ---------- search (random starts, then hill climbing).  The score uses tstar(), which is certified; so every ribbon that is printed is certified, only the maximum over the parameters is a search ----------
/// parameters in units of D: phi = p0 D^2, b0 = exp(p1) D, b1 = p2 D^2, b2 = p3 D^2, E = p4 D, tau = p5
fn mk(d: f64, p: &[f64; 6], cap: u8) -> Curve { let mut c = Curve::ribbon(d, p[0] * d * d, [p[1].exp() * d, p[2] * d * d, p[3] * d * d], cap, 1.0); c.ee = p[4] * d; c.tau = p[5]; c }
/// strip area over [0, t] divided by (f(t) - f(0))^2, and the rise
fn eps(c: &Curve, t: f64) -> (f64, f64) { let e = c.legs[1].e; let a = -std::f64::consts::PI * (e[0] * t + e[1] * t * t / 2.0 + e[2] * t * t * t / 6.0); let w = c.f(0, t); (a / (w * w), w) }
fn climb(boxes: &[([f64; 6], [f64; 6])], secs: f64, th: usize, seed: u64, score: &(dyn Fn(&[f64; 6]) -> f64 + Sync)) -> (f64, [f64; 6], usize) {
    let t0 = std::time::Instant::now(); let v: Vec<(f64, [f64; 6], usize)> = std::thread::scope(|s| { let h: Vec<_> = (0..th).map(|k| s.spawn(move || { let mut g = Rng(seed * 7919 + 104729 * (k as u64 + 1)); for _ in 0..20 { g.u(); } let mut best = (f64::MIN, [0.0; 6]); let mut n = 0;
        while t0.elapsed().as_secs_f64() < secs { let (lo, hi) = boxes[g.n(boxes.len())]; let mut cur = (f64::MIN, [0.0; 6]);
            for _ in 0..40 { let p: [f64; 6] = std::array::from_fn(|i| lo[i] + (hi[i] - lo[i]) * g.u()); let r = score(&p); n += 1; if r > cur.0 { cur = (r, p); } if t0.elapsed().as_secs_f64() > secs { break } }
            let mut h = 0.2; let mut bad = 0; while h > 1e-5 && t0.elapsed().as_secs_f64() < secs { let one = g.n(6); let all = g.n(2) == 0; let p: [f64; 6] = std::array::from_fn(|i| if all || i == one { (cur.1[i] + h * (hi[i] - lo[i]) * (g.u() + g.u() - 1.0)).clamp(lo[i], hi[i]) } else { cur.1[i] }); let r = score(&p); n += 1; if r > cur.0 { cur = (r, p); bad = 0; } else { bad += 1; if bad > 25 { h *= 0.5; bad = 0; } } }
            if cur.0 > best.0 { best = cur; } }
        (best.0, best.1, n) })).collect(); h.into_iter().map(|h| h.join().unwrap()).collect() });
    let n = v.iter().map(|x| x.2).sum(); let b = v.into_iter().max_by(|a, b| a.0.partial_cmp(&b.0).unwrap()).unwrap(); (b.0, b.1, n)
}
fn describe(c: &Curve, tl: f64) -> String { let r = tstar(c, tl); let t = r.lo; let (e, w) = eps(c, t); let e1 = c.legs[1].e; let mut c2 = c.clone(); for l in &mut c2.legs { l.hi = t; } let u = Ctx::new(&c2).u;
    format!("T* {:.6} ({}) w {:.5e} eps {:.4e} T*sqrt(area) {:.4} T*^2 D {:.4} | phi {:e} b0 {:e} b1 {:e} b2 {:e} E {:e} tau {} | embedded {} caplemma {}\n      first: {}", t, r.end, w, e, t * e.sqrt() * w, t * t * c.c1, -c.c2, -e1[0], -e1[1], -e1[2], c.ee, c.tau, embedded(c, t), cap_lemma(&c2, u), r.first.map_or("-".into(), |s| s.show())) }
fn arg(a: &[String], k: &str, d: f64) -> f64 { a.iter().position(|x| x == k).map_or(d, |i| a[i + 1].parse().expect(k)) }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let th = arg(&a, "-th", 10.0) as usize; let t0 = std::time::Instant::now(); validate(th);
    match a.get(1).map(|s| s.as_str()).unwrap_or("") {
        "one" => { // one -d D -phi PHI -b0 -b1 -b2 -e E -tau TAU -t T -cap 1|2 [-show n]
            let mut c = Curve::ribbon(arg(&a, "-d", 0.001), arg(&a, "-phi", 0.0), [arg(&a, "-b0", 1e-6), arg(&a, "-b1", 0.0), arg(&a, "-b2", 0.0)], arg(&a, "-cap", 1.0) as u8, arg(&a, "-t", 5.0)); c.ee = arg(&a, "-e", 0.0); c.tau = arg(&a, "-tau", 1.0); let t = c.legs[0].hi;
            let r = gate(&format!("{c:?}"), &c, t.ceil() as i32, th); println!("  embedded: {}; cap lemma (no two corners on the cap): {}", embedded(&c, t), cap_lemma(&c, Ctx::new(&c).u)); for s in r.sq.iter().take(arg(&a, "-show", 10.0) as usize) { println!("  {}", s.show()); } }
        "tstar" => { let mut c = Curve::ribbon(arg(&a, "-d", 0.001), arg(&a, "-phi", 0.0), [arg(&a, "-b0", 1e-6), arg(&a, "-b1", 0.0), arg(&a, "-b2", 0.0)], arg(&a, "-cap", 1.0) as u8, 1.0); c.ee = arg(&a, "-e", 0.0); c.tau = arg(&a, "-tau", 1.0);
            let r = tstar(&c, arg(&a, "-tlim", 60.0)); let x0 = std::time::Instant::now(); let _ = tstar(&c, arg(&a, "-tlim", 60.0)); println!("  {c:?}: {} {:.9} {:.9} ({:.4} s)", r.end, r.lo, r.hi, x0.elapsed().as_secs_f64()); if let Some(s) = r.first { println!("  {}", s.show()); } }
        "thick" => { // longest ribbon with area >= eps0 s^2, s = its own rise: -secs S -eps0 E, then the values of D
            let (secs, e0, cap) = (arg(&a, "-secs", 60.0), arg(&a, "-eps0", 0.5), arg(&a, "-cap", 1.0) as u8); let wide = arg(&a, "-wide", 0.0);
            for d in a.iter().skip_while(|x| *x != "-ds").skip(1).map_while(|x| x.parse::<f64>().ok()) { let m = d.powf(-0.5); let bx = [([-1.0, -16.0, 0.0, -2.0, 0.5 * wide, 1.0], [2.0, -3.0, 1.5 * m, 0.5, wide, if wide > 0.0 { 21.0 } else { 1.0 }]), ([-1.0, -16.0, 0.0, -2.0, 0.5 * wide, 1.0], [if wide > 0.0 { 40.0 } else { 2.0 }, -1.4, 1.5 * m * (1.0 + 10.0 * wide), 0.5, wide, if wide > 0.0 { 3.0 } else { 1.0 }]),
                    ([-0.5, -9.0 + d.ln(), 0.0, -4.0 * d, 0.5 * wide, 1.0], [-0.5 + d, -0.5 + d.ln(), 2.0 * d.sqrt(), 0.0, wide, if wide > 0.0 { 21.0 } else { 1.0 }]), ([0.0, -24.0, -0.01, -0.001, 0.5 * wide, 1.0], [8.0, -11.0, 0.01, 0.001, wide, if wide > 0.0 { 21.0 } else { 1.0 }])]; // equal distances; thin
                let (_, p, n) = climb(&bx, secs, th, 1, &|p| { let c = mk(d, p, cap); let r = tstar(&c, 1.6 * m); let t = r.lo; if t < 0.5 { return t } let e = eps(&c, t).0; if e < e0 { t.min(2.0) * 0.1 } else { t } }); println!("  D {d} evaluations {n}: {}", describe(&mk(d, &p, cap), 1.6 * m)); } }
        "formula" => { // first order formulas against certified enclosures: free corner L, the other three corners on the curve; -G = r_L^2 - F(L) up to a factor 1 + O(D)
            let (d, phi, b0, b1, b2) = (0.001, 2e-7, 1e-5, 2e-6, -5e-7); let c = Curve::ribbon(d, phi, [b0, b1, b2], 1, 30.0); let x = Ctx::new(&c); let t = 5.5; let p4 = 4.0 * std::f64::consts::PI; let (b, db) = (|t: f64| b0 + b1 * t + 0.5 * b2 * t * t, |t: f64| b1 + b2 * t); println!("  D {d} phi {phi} b {b0} + {b1} t + {b2} t^2/2 at t = {t}; W: strand of the two upper corners, R: strand of the lower ones");
            for k in [1i32, 2, 4, 8] { let kf = k as f64; let dt = d - phi * (t + 0.5 * kf); // mean slope between the turns t and t + k
                for (w, r) in [(0u8, 0u8), (0, 1), (1, 1), (1, 0)] { let e = x.ev(false, &[(w, 5 + k), (r, 5), (r, 5), (w, 5 + k)], false, pt(0.5)); let h = kf * dt + if r == 1 { b(t) } else { 0.0 } - if w == 1 { b(t + kf) } else { 0.0 }; let sl = (d - phi * t - if r == 1 { db(t) } else { 0.0 }) - (d - phi * (t + kf) - if w == 1 { db(t + kf) } else { 0.0 }); let f = h / p4 * (sl + h * d / 2.0); println!("  k {k} W {} R {}: certified r_L^2 - F = {:.5e} (width {:.1e}), first order {:.5e}", ["O", "I"][w as usize], ["O", "I"][r as usize], -e.g.mid(), e.g.w(), f); } }
            for w in [0u8, 1] { let e = x.ev(false, &[(w, 7), (w, 6), (w, 5), (w, 6)], false, pt(0.5)); println!("  three corners on turns t+1, t+2, t+1 of leg {}: certified {:.5e} (width {:.1e}), first order {:.5e}", ["O", "I"][w as usize], -e.g.mid(), e.g.w(), if w == 0 { phi } else { phi + b2 }); } }
        "grid" => { // table: s, n, eps fixed; b1 from the area over the first n turns
            let secs = arg(&a, "-secs", 5.0); let cap = arg(&a, "-cap", 1.0) as u8;
            for s in [0.01, 0.03, 0.1] { for n in [10.0, 20.0, 40.0] { for e in [0.01, 0.03, 0.1, 0.25] { let d: f64 = s / n; let bm = e * d * n / std::f64::consts::PI; // mean of b, in units of D
                for lin in [true, false] { let fix = |p: &[f64; 6]| { let mut q = *p; let b0 = p[1].exp() * bm; q[1] = b0.ln(); if lin { q[3] = 0.0 } q[2] = (bm - b0 - q[3] * d * n * n / 6.0) * 2.0 / (n * d); q };
                    let r = bm / d; let f = 4.0 / (n * n * d); let tl = (2.2 / d.sqrt()).max(n); let eq = |m: f64| ([-0.5, -5.0, 0.0, -3.0 / (m * m), 0.0, 1.0], [-0.5 + 1.0 / (m * m), 0.0, 0.0, 0.0, 0.0, 1.0]); // eq: equal distances, phi close to -D^2/2
                    let bx = [eq(n), eq(1.0 / d.sqrt()), eq(2.0 / d.sqrt()), ([-1.0, -9.0, 0.0, -3.0 * r, 0.0, 1.0], [2.0, 0.7, 0.0, 3.0 * r, 0.0, 1.0]), ([0.0, -9.0, 0.0, -3.0 * r / n, 0.0, 1.0], [f.max(40.0) * 4.0, 0.7, 0.0, 3.0 * r / n, 0.0, 1.0]), ([0.0, -9.0, 0.0, -3.0 * r / n, 0.0, 1.0], [0.6 / d, 0.7, 0.0, 6.0 * r / n, 0.0, 1.0])];
                    let (_, p, k) = climb(&bx, if lin { 0.3 * secs } else { secs }, th, arg(&a, "-seed", 2.0) as u64, &|p| { let c = mk(d, &fix(p), cap); if (0..=64).any(|i| { let t = n * i as f64 / 64.0; c.f(0, t) - c.f(1, t) <= 0.0 }) { return -1.0 } tstar(&c, tl).lo }); // b > 0 on all of [0, n]: the area belongs to n turns
                    println!("  s {s} n {n} eps {e} {} ({k} ev.): {}", if lin { "b linear" } else { "b quadratic" }, describe(&mk(d, &fix(&p), cap), tl)); } } } } }
        "range" => { // for (s, n): least eps of the thick kind, greatest eps of the thin kind, among ribbons with T* >= n
            let secs = arg(&a, "-secs", 60.0); let cap = arg(&a, "-cap", 1.0) as u8;
            for s in [0.01, 0.03, 0.1] { for n in [10.0f64, 20.0, 40.0] { let d: f64 = s / n; for kind in ["least thick", "greatest thick", "greatest thin", "greatest equal", "least equal"] { if arg(&a, "-equal", 0.0) == 1.0 && !kind.ends_with("equal") { continue } if arg(&a, "-thin", 0.0) == 1.0 && kind != "greatest thin" { continue }
                let th1 = kind.ends_with("thick"); let eqk = kind.ends_with("equal"); let f = 4.0 / (n * n * d); let bx = if eqk { [([-0.5, -9.0 + d.ln(), 0.0, -4.0 / (n * n), 0.0, 1.0], [-0.5 + 1.0 / (n * n), -0.5 + d.ln(), 2.0 / n, 0.0, 0.0, 1.0])] } else if th1 { [([-0.6, -16.0, 0.3 * n, -2.0, 0.0, 1.0], [1.0, -4.0, 1.5 * d.powf(-0.5).max(n), 0.0, 0.0, 1.0])] } else { { let q = d * f / (12.6 * n); let l = (d * d * f / 12.6).ln(); [([0.0, l - 8.0, -q, -q / n, 0.0, 1.0], [0.6 * f, l, q, q / n, 0.0, 1.0])] } };
                let (v, p, k) = climb(&bx, secs, th, 3, &|p| { let c = mk(d, p, cap); let r = tstar(&c, n); let t = r.lo; if t < n { return t - 1000.0 } let e = eps(&c, n).0; match kind { "least thick" => if e < 1.0 { -500.0 } else { -e }, "greatest thick" => e, "least equal" => -e, _ => if e > 1.0 { -500.0 } else { e.ln() } } });
                println!("  s {s} n {n} {kind} ({k} ev.) {}: {}", if v > -400.0 { "FOUND" } else { "none with T* >= n" }, describe(&mk(d, &p, cap), n)); } } } }
        _ => {}
    }
    println!("time {:.1} s", t0.elapsed().as_secs_f64());
}
fn three(a: usize, b: usize, c: usize, d: usize) -> bool { (a == b && b == c) || (a == b && b == d) || (a == c && c == d) || (b == c && c == d) }
