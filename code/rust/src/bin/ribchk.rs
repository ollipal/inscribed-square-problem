//! ribchk: second, independent count of all inscribed squares of a ribbon.
//! Shares no code and no reduction with ribbon33.rs.
//!
//! CURVE. |z|^2 = 1 + F_l(t), arg z = 2 pi t, 0 <= t <= T, F_0 = D t - phi t^2/2, F_1 = F_0 - b0 - b1 t - b2 t^2/2, and the radial segment (cap) at angle 0 with
//! |z|^2 = 1 - b0 p, 0 <= p <= 1.  Every parameter is the interval of its two neighbouring doubles, so it contains the decimal number that was typed.
//!
//! METHOD: the plane of pairs of corners.  P0, P1 on the curve are the two unknowns (a side of the square, counter-clockwise), with e = P1 - P0 the other corners are
//! P3 = P0 + i e and P2 = P1 + i e.  All pairs (P0, P1) are covered by boxes; a box is thrown away if P3 is off every strand at its angle, or P2 is.
//!   Frame: P0 = (r0, 0), P1 = r1 (cos, sin)(2 pi delta).  Unknowns: s = t0 (or p on the cap) and delta.  Then
//!     |P3|^2 = |P0|^2 + E, |P2|^2 = |P1|^2 + E, E = |e|^2 - 2 r0 r1 sin(2 pi delta) = (r1 - r0)^2 + 2 r0 r1 (1 - cos - sin).
//!   Step 1 (no strands): P3 has to lie in the ring, so |E| <= w.  Bisection over all delta in [-1/2, 1/2] leaves delta near 0 ("small") and near 1/4 ("large").
//!   Step 2: for each pair of strands of P0, P1 and each strand for P3: the part of the box where P3 can be on this strand (interval Newton in delta).  Outside of these parts P3 is off every strand.
//!   Step 3: on this part P2 is compared with the strands at its angle (they are ordered: F' > 0 is checked on [-3, T+3], which contains every t that is compared).  "off" = the mean value form of (level of P2 - strand) does not contain 0.
//!     What is left is split in s, or is shown to contain exactly one square (Krawczyk operator in (s, delta)), or is reported as undecided.
//!   Every square is counted once: without a corner on the cap P0 is the corner with the largest t; with one, P0 is the corner on the cap.
//! NEAR THE DIAGONAL (P1 -> P0 on the same strand).  Three corners of a small square on one strand (same leg, all three t within 1/2) are impossible: at the middle one, V, the
//!   other two are V(1+z), V(1+iz), and log(1+iz)/log(1+z) has argument pi/2 up to 2 asin(|z|/(2(1-|z|))), while both logarithms lie within atan(max F'/(4 pi (1+min F))) of the imaginary
//!   axis.  `diagonal()` checks the numbers.  So P3 is on another strand and |e| is bounded below by the gaps; no box has to shrink to the diagonal.
//! TWO CORNERS ON THE CAP: `two_on_cap()`, a separate argument with checked hypotheses.
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::sync::atomic::{AtomicUsize, Ordering};

// ---------------------------------------------------------------- intervals: exact zeros stay exact, sums rounded by the sign of the rounding error
#[derive(Clone, Copy, Debug, PartialEq)]
struct Iv { a: f64, b: f64 }
fn add_dn(x: f64, y: f64) -> f64 { let s = x + y; let v = s - x; let e = (x - (s - v)) + (y - v); if e < 0.0 { s.next_down() } else { s } }
fn add_up(x: f64, y: f64) -> f64 { -add_dn(-x, -y) }
impl Iv {
    const Z: Iv = Iv { a: 0.0, b: 0.0 };
    fn new(a: f64, b: f64) -> Iv { if !(a <= b && a.is_finite() && b.is_finite()) { panic!("bad interval {a} {b}") } Iv { a, b } }
    fn p(x: f64) -> Iv { Iv::new(x, x) }
    fn around(x: f64) -> Iv { if x == 0.0 { Iv::Z } else { Iv::new(x.next_down(), x.next_up()) } }
    fn m(self) -> f64 { let c = self.a + 0.5 * (self.b - self.a); c.clamp(self.a, self.b) }
    fn wid(self) -> f64 { self.b - self.a }
    fn abs_max(self) -> f64 { self.a.abs().max(self.b.abs()) }
    fn has0(self) -> bool { self.a <= 0.0 && self.b >= 0.0 }
    fn meet(self, o: Iv) -> Option<Iv> { let (a, b) = (self.a.max(o.a), self.b.min(o.b)); if a <= b { Some(Iv { a, b }) } else { None } }
    fn inside(self, o: Iv) -> bool { self.a > o.a && self.b < o.b }
    fn sq(self) -> Iv { if self == Iv::Z { return self } let (x, y) = (self.a * self.a, self.b * self.b); if self.has0() { Iv::new(0.0, x.max(y).next_up()) } else { Iv::new(x.min(y).next_down().max(0.0), x.max(y).next_up()) } }
    fn root(self) -> Iv { assert!(self.a > 0.0, "root"); Iv::new(self.a.sqrt().next_down(), self.b.sqrt().next_up()) }
}
impl Add for Iv { type Output = Iv; fn add(self, o: Iv) -> Iv { Iv::new(add_dn(self.a, o.a), add_up(self.b, o.b)) } }
impl Neg for Iv { type Output = Iv; fn neg(self) -> Iv { Iv { a: -self.b, b: -self.a } } }
impl Sub for Iv { type Output = Iv; fn sub(self, o: Iv) -> Iv { self + (-o) } }
impl Mul for Iv { type Output = Iv; fn mul(self, o: Iv) -> Iv { if self == Iv::Z || o == Iv::Z { return Iv::Z } if self.a == 1.0 && self.b == 1.0 { return o } if o.a == 1.0 && o.b == 1.0 { return self }
    let q = [self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b]; let (mut l, mut h) = (q[0], q[0]); for x in &q[1..] { l = l.min(*x); h = h.max(*x); } Iv::new(l.next_down(), h.next_up()) } }
impl Div for Iv { type Output = Iv; fn div(self, o: Iv) -> Iv { assert!(!o.has0(), "division"); let r = Iv::new((1.0 / o.b).next_down(), (1.0 / o.a).next_up()); self * r } }
fn pi2() -> Iv { let p = std::f64::consts::PI; Iv::new(2.0 * p, 2.0 * p.next_up()) } // the double PI is below pi, the next one above
/// sin x and 1 - cos x at one double |x| <= 3.3, series with the bound |x|^n/n! * 1/(1 - |x|^2/..) for the rest
fn sc_pt(x: f64) -> (Iv, Iv) {
    assert!(x.abs() <= 3.3); if x == 0.0 { return (Iv::Z, Iv::Z) }
    let xi = Iv::p(x); let x2 = xi.sq(); let n = if x.abs() < 0.3 { 7 } else { 17 };
    // Horner: sin = x (1 - x2/(2*3) (1 - x2/(4*5) (...))),  1 - cos = x2/2 (1 - x2/(3*4) (1 - x2/(5*6) (...))); the innermost bracket is in [0, 1] since its series alternates and decreases
    let (mut s, mut c) = (Iv::new(0.0, 1.0), Iv::new(0.0, 1.0));
    for k in (1..=n).rev() { let k = k as f64; s = Iv::p(1.0) - x2 / Iv::p(2.0 * k * (2.0 * k + 1.0)) * s; c = Iv::p(1.0) - x2 / Iv::p((2.0 * k + 1.0) * (2.0 * k + 2.0)) * c; }
    (xi * s, x2 * Iv::p(0.5) * c)
}
/// (sin, 1 - cos) over an interval: centre and Lipschitz bound (|d sin| <= 1, |d(1-cos)| <= |sin| <= max |x|)
fn sc(x: Iv) -> (Iv, Iv) { let m = x.m(); let (s, c) = sc_pt(m); let h = (x.b - m).max(m - x.a).next_up(); let k = (h * x.abs_max().min(1.0)).next_up(); (s + Iv::new(-h, h), c + Iv::new(-k, k)) }
/// atan over an interval, |x| <= 0.3: Horner of the series with n terms; the rest is in [0, 1] times the next term (alternating, decreasing)
fn at_pt(x: f64) -> Iv { assert!(x.abs() <= 0.3, "atan argument {x}"); if x == 0.0 { return Iv::Z } let n = if x.abs() < 0.05 { 7 } else { 17 }; let y = Iv::p(x).sq(); let mut s = Iv::new(0.0, (1.0 / (2 * n + 1) as f64).next_up()); for k in (0..n).rev() { s = Iv::p(1.0) / Iv::p(2.0 * k as f64 + 1.0) - y * s; } Iv::p(x) * s }
fn at(x: Iv) -> Iv { Iv::new(at_pt(x.a).a, at_pt(x.b).b) }

// ---------------------------------------------------------------- value and the two partial derivatives (by s and by delta)
#[derive(Clone, Copy, Debug)]
struct J { v: Iv, s: Iv, d: Iv }
fn con(v: Iv) -> J { J { v, s: Iv::Z, d: Iv::Z } }
fn num(x: f64) -> J { con(Iv::p(x)) }
impl Add for J { type Output = J; fn add(self, o: J) -> J { J { v: self.v + o.v, s: self.s + o.s, d: self.d + o.d } } }
impl Sub for J { type Output = J; fn sub(self, o: J) -> J { J { v: self.v - o.v, s: self.s - o.s, d: self.d - o.d } } }
impl Neg for J { type Output = J; fn neg(self) -> J { J { v: -self.v, s: -self.s, d: -self.d } } }
impl Mul for J { type Output = J; fn mul(self, o: J) -> J { J { v: self.v * o.v, s: self.v * o.s + self.s * o.v, d: self.v * o.d + self.d * o.v } } }
impl Div for J { type Output = J; fn div(self, o: J) -> J { let q = self.v / o.v; J { v: q, s: (self.s - q * o.s) / o.v, d: (self.d - q * o.d) / o.v } } }
impl J {
    fn sq(self) -> J { let t = self.v + self.v; J { v: self.v.sq(), s: t * self.s, d: t * self.d } }
    fn root(self) -> J { let r = self.v.root(); let h = r + r; J { v: r, s: self.s / h, d: self.d / h } }
    fn atan(self) -> J { let q = Iv::p(1.0) + self.v.sq(); J { v: at(self.v), s: self.s / q, d: self.d / q } }
    fn k(self, x: Iv) -> J { J { v: self.v * x, s: self.s * x, d: self.d * x } }
}

// ---------------------------------------------------------------- the curve
#[derive(Clone, Debug)]
struct Rib { c1: Iv, c2: Iv, e: [Iv; 3], t: f64, legs: usize, cap: bool, name: String }
/// a corner on leg l at t = (s) + o + x; o exact
#[derive(Clone, Copy)]
struct Pl { sg: f64, l: usize, o: f64, x: J }
impl Rib {
    fn new(d: f64, phi: f64, b: [f64; 3], t: f64, legs: usize, cap: bool) -> Rib { Rib { c1: Iv::around(d), c2: -Iv::around(phi), e: [-Iv::around(b[0]), -Iv::around(b[1]), -Iv::around(b[2])], t, legs, cap, name: format!("D {d} phi {phi:e} b0 {:e} b1 {:e} b2 {:e} T {t} legs {legs} cap {cap}", b[0], b[1], b[2]) } }
    fn f(&self, l: usize, t: Iv) -> Iv { let r = self.c1 * t + self.c2 * t.sq() * Iv::p(0.5); if l == 0 { r } else { r + self.e[0] + self.e[1] * t + self.e[2] * t.sq() * Iv::p(0.5) } }
    fn df(&self, l: usize, t: Iv) -> Iv { let r = self.c1 + self.c2 * t; if l == 0 { r } else { r + self.e[1] + self.e[2] * t } }
    fn ff(&self, l: usize, t: f64) -> f64 { let mut r = self.c1.m() * t + 0.5 * self.c2.m() * t * t; if l == 1 { r += self.e[0].m() + self.e[1].m() * t + 0.5 * self.e[2].m() * t * t } r }
    /// sum of sg_j F_{l_j}(s + o_j + x_j) (s left out if s is None), collected coefficient by coefficient: equal parts cancel exactly
    fn sum(&self, s: Option<Iv>, q: &[Pl]) -> J {
        let s = s.map_or(num(0.0), |v| J { v, s: Iv::p(1.0), d: Iv::Z }); let mut tot = num(0.0);
        for part in 0..2 { // 0: common polynomial, all corners; 1: the additional polynomial of leg 1
            let (mut n, mut o1, mut o2) = (0.0, 0.0, 0.0); let mut y1 = num(0.0); let mut y2 = num(0.0);
            for p in q { if part == 1 && p.l == 0 { continue } n += p.sg; o1 += p.sg * p.o; o2 += p.sg * p.o * p.o; let t = p.x.sq() + p.x.k(Iv::p(2.0 * p.o)); if p.sg > 0.0 { y1 = y1 + p.x; y2 = y2 + t } else { y1 = y1 - p.x; y2 = y2 - t } }
            let y1 = y1 + num(o1); let y2 = y2 + num(o2); let n = num(n);
            let (k0, k1, k2) = if part == 0 { (Iv::Z, self.c1, self.c2) } else { (self.e[0], self.e[1], self.e[2]) };
            tot = tot + n.k(k0) + (n * s + y1).k(k1) + ((n * s.sq() + y2).k(Iv::p(0.5)) + s * y1).k(k2);
        } tot }
}
fn positive(lo: f64, hi: f64, g: &dyn Fn(Iv) -> Iv) -> bool { if hi < lo { return true } let mut st = vec![(lo, hi)]; let mut n = 0; while let Some((a, b)) = st.pop() { n += 1; if n > 100_000 { return false } if g(Iv::new(a, b)).a > 0.0 { continue } if b - a < 1e-9 { return false } let m = a + 0.5 * (b - a); st.push((a, m)); st.push((m, b)); } true }
fn pos_quad(lo: f64, hi: f64, k: [Iv; 3]) -> bool { positive(lo, hi, &|t| k[0] + t * k[1] + t.sq() * k[2] * Iv::p(0.5)) }

struct Ck<'a> { c: &'a Rib, ds: f64, two_pi: Iv, inv: Iv, log: Vec<String> }
/// P0: leg l0 or the cap; P1: leg l1, whole number n1; large: the square goes round the hole
#[derive(Clone, Copy, Debug)]
struct Pair { cap: bool, large: bool, l0: usize, l1: usize, n1: i32 }
#[derive(Clone, Copy)]
struct Geo { f0: J, d: J, e: J, x2: J, x3: J }
#[derive(Clone, Debug)]
struct Sq { pr: Pair, l: [usize; 4], t: [Iv; 4], side: f64, tmax: f64 }
#[derive(Default)]
struct Out { sq: Vec<Sq>, und: Vec<String>, triples: u64, boxes: u64 }
fn base(large: bool, j: usize) -> f64 { if large { [0.0, 0.25, 0.5, -0.25][j] } else { 0.0 } }

impl<'a> Ck<'a> {
    fn new(c: &'a Rib) -> Result<Ck<'a>, String> {
        let mut log = vec![]; let tp = pi2(); let t = c.t;
        for l in 0..c.legs { let g = |x: Iv| c.df(l, x); if !positive(-3.0, t + 3.0, &g) { return Err(format!("F_{l}' > 0 on [-3, T+3] not proved")) } }
        let (mut lo, mut hi, mut sl) = (0.0f64, 0.0f64, 0.0f64); for l in 0..c.legs { lo = lo.min(c.f(l, Iv::p(0.0)).a); hi = hi.max(c.f(l, Iv::p(t)).b); sl = sl.max(c.df(l, Iv::new(-3.0, t + 3.0)).b); } // F monotone
        let w = (hi - lo).next_up(); if w > 0.15 || lo < -0.1 { return Err(format!("ring too wide: {w}")) }
        // step 1: |E| <= w for some levels in [lo, hi]: all delta in [-1/2, 1/2] outside two short intervals are excluded
        let r2 = Iv::new(1.0, 1.0) + Iv::new(lo, hi); let r = r2.root(); let dr2 = (r - r).sq(); let n = 40_000; let (mut s, mut l) = (0.0f64, 0.0f64);
        for i in 0..n { let d = Iv::new((i as f64 / n as f64 - 0.5).next_down(), ((i + 1) as f64 / n as f64 - 0.5).next_up()); let (sn, cm) = sc(d * tp); let e = dr2 + r2 * Iv::p(2.0) * (cm - sn); if e.b < -w || e.a > w { continue }
            if d.abs_max() < 0.1 { s = s.max(d.abs_max()) } else if (d - Iv::p(0.25)).abs_max() < 0.1 { l = l.max((d - Iv::p(0.25)).abs_max()) } else { return Err(format!("step 1 leaves delta = {d:?}")) } }
        let ds = s.max(l) + 1e-9; log.push(format!("step 1: levels in [{lo:.6}, {hi:.6}]; delta within {s:.6} of 0 or within {l:.6} of 1/4, all other delta excluded"));
        // diagonal lemma
        let mn = 1.0 + lo; let z = (((r - r).abs_max() + r2.b * tp.b * ds) / mn.sqrt()) * 1.0001; let ang = 2.0 * (z / (2.0 * (1.0 - z))).asin() + 2.0 * (sl / (4.0 * 3.14159 * mn)).atan(); if !(z < 0.3 && ang < 1.5) { return Err(format!("diagonal lemma: |z| {z} angle {ang}")) }
        log.push(format!("diagonal lemma: |e/V| <= {z:.5}, sum of angles {ang:.5} < pi/2: no three corners of a small square on one strand"));
        if c.cap { let r = two_on_cap(c); log.push(format!("two corners on the cap: {}", if r { "excluded" } else { "NOT excluded" })); if !r { return Err("two corners on the cap not excluded".into()) } }
        Ok(Ck { c, ds, two_pi: tp, inv: Iv::p(1.0) / tp, log })
    }
    fn embedded(&self) -> bool { let c = self.c; if c.legs < 2 { return true } // F_1 < F_0 at the same angle, F_0(t) < F_1(t+1); F' > 0 is known
        let b = [-c.e[0], -c.e[1], -c.e[2]]; let h = Iv::p(0.5); // F_1(t+1) - F_0(t) = c1 + c2 (t + 1/2) + e0 + e1 (t+1) + e2 (t+1)^2/2
        pos_quad(0.0, c.t, b) && pos_quad(0.0, c.t - 1.0, [c.c1 + c.c2 * h + c.e[0] + c.e[1] + c.e[2] * h, c.c2 + c.e[1] + c.e[2], c.e[2]]) }
    fn geo(&self, p: &Pair, s: Iv, d: Iv) -> Geo {
        let c = self.c; let d = J { v: d, s: Iv::Z, d: Iv::p(1.0) }; let one = num(1.0); let o1 = p.n1 as f64 + base(p.large, 1); let p1 = Pl { sg: 1.0, l: p.l1, o: o1, x: d };
        let (f0, f10) = if p.cap { let f0 = J { v: c.e[0] * s, s: c.e[0], d: Iv::Z }; (f0, c.sum(None, &[p1]) - f0) } else { (c.sum(Some(s), &[Pl { sg: 1.0, l: p.l0, o: 0.0, x: num(0.0) }]), c.sum(Some(s), &[p1, Pl { sg: -1.0, l: p.l0, o: 0.0, x: num(0.0) }])) };
        let r0 = (one + f0).root(); let r1 = (one + f0 + f10).root(); let dr = f10 / (r0 + r1);
        let (sn, cm) = sc(d.v * self.two_pi); let sn_ = J { v: sn, s: Iv::Z, d: self.two_pi * (Iv::p(1.0) - cm) }; let cm_ = J { v: cm, s: Iv::Z, d: self.two_pi * sn }; let rr = (r0 * r1).k(Iv::p(2.0));
        if !p.large { let a = dr - r1 * cm_; let y = r1 * sn_; // P1 - P0 = (a, y); P3 = (r0 - y, a); P2 = (r0 + a - y, a + y)
            Geo { f0, d, e: dr.sq() + rr * (cm_ - sn_), x3: (a / (r0 - y)).atan().k(self.inv), x2: ((a + y) / (r0 + a - y)).atan().k(self.inv) } }
        else { let u = r1 * sn_; let v = r1 * cm_; // P1 = (-u, r1 - v); i P3 = (r0 + u, v - dr); -P2 = (r1 - v + u, v - dr + u)
            Geo { f0, d, e: dr.sq() + rr * (cm_ + sn_), x3: ((v - dr) / (r0 + u)).atan().k(self.inv), x2: ((v - dr + u) / (r1 - v + u)).atan().k(self.inv) } }
    }
    /// level of P3 minus strand (l3, n3)
    fn phi3(&self, p: &Pair, s: Iv, g: &Geo, l3: usize, n3: i32) -> J { let c = self.c; let q = Pl { sg: -1.0, l: l3, o: n3 as f64 + base(p.large, 3), x: g.x3 }; if p.cap { g.f0 + g.e + c.sum(None, &[q]) } else { c.sum(Some(s), &[Pl { sg: 1.0, l: p.l0, o: 0.0, x: num(0.0) }, q]) + g.e } }
    /// (level of P2 minus strand (l2, n2)) minus phi3
    fn diff(&self, p: &Pair, s: Iv, g: &Geo, l3: usize, n3: i32, l2: usize, n2: i32) -> J { let c = self.c; let q = [Pl { sg: 1.0, l: p.l1, o: p.n1 as f64 + base(p.large, 1), x: g.d }, Pl { sg: 1.0, l: l3, o: n3 as f64 + base(p.large, 3), x: g.x3 }, Pl { sg: -1.0, l: l2, o: n2 as f64 + base(p.large, 2), x: g.x2 }, Pl { sg: -1.0, l: p.l0, o: 0.0, x: num(0.0) }];
        if p.cap { c.sum(None, &q[..3]) - g.f0 } else { c.sum(Some(s), &q) } }
    /// the part of [delta] where P3 can be on its strand, for s in the box
    fn tube(&self, p: &Pair, s: Iv, mut d: Iv, l3: usize, n3: i32) -> Option<Iv> {
        let sc = Iv::p(s.m()); for _ in 0..8 { let dc = Iv::p(d.m()); let g0 = self.geo(p, sc, dc); let f = self.phi3(p, sc, &g0, l3, n3).v; let g = self.geo(p, s, d); let j = self.phi3(p, s, &g, l3, n3); if j.d.has0() { panic!("P3 not monotone in delta") }
            let n = dc - (f + j.s * (s - sc)) / j.d; let e = d.meet(n)?; let done = e.wid() > 0.6 * d.wid(); d = e; if done { break } } Some(d) }
    /// is a corner at t = s + o + x certainly not allowed (off the ends; later than P0)?
    fn off_end(&self, p: &Pair, s: Iv, o: f64, x: Iv) -> bool { let y = Iv::p(o) + x; let t = if p.cap { y } else { s + y }; t.b < 0.0 || t.a > self.c.t || (!p.cap && y.a > 0.0) }
    fn same(&self, p: &Pair, a: (usize, i32), b: (usize, i32), c: (usize, i32)) -> bool { !p.large && a == b && b == c }
    /// one pair of strands for (P0, P1), s-range s0: everything
    fn pair(&self, p: &Pair, s0: Iv, r: &mut Out) {
        let c = self.c; let top = if p.cap { c.t as i32 + 1 } else { 0 }; let bot = if p.cap { 0 } else { -(s0.b.floor() as i32 + 1) };
        for l3 in 0..c.legs { for n3 in bot..=top { let (k0, k1, k3) = ((p.l0, 0), (p.l1, p.n1), (l3, n3)); if !p.cap && self.same(p, k0, k1, k3) { continue }
            r.triples += 1; let Some(d) = self.tube(p, s0, Iv::new(-self.ds, self.ds), l3, n3) else { continue };
            if self.off_end(p, s0, p.n1 as f64 + base(p.large, 1), d) { continue } let g = self.geo(p, s0, d); if self.off_end(p, s0, n3 as f64 + base(p.large, 3), g.x3.v) { continue }
            let (sc, dc) = (Iv::p(s0.m()), Iv::p(d.m())); let gc = self.geo(p, sc, dc); let j = self.phi3(p, s0, &g, l3, n3); let jc = self.phi3(p, sc, &gc, l3, n3);
            for l2 in 0..c.legs { // strands are ordered in n2: P2 above strand n2 => above all lower ones
                let tt = if p.cap { 0.0 } else { s0.m() } + base(p.large, 2) + gc.x2.v.m(); let lev = (gc.f0.v + gc.e.v).m() + { let o1 = Pl { sg: 1.0, l: p.l1, o: p.n1 as f64 + base(p.large, 1), x: gc.d }; if p.cap { c.sum(None, &[o1]) - gc.f0 } else { c.sum(Some(sc), &[o1, Pl { sg: -1.0, l: p.l0, o: 0.0, x: num(0.0) }]) } }.v.m();
                let (mut a, mut b) = (bot, top); while a < b { let m = (a + b).div_euclid(2); if c.ff(l2, tt + m as f64) < lev { a = m + 1 } else { b = m } } // floating point only chooses where to start
                let start = a; let mut test = |n2: i32| -> i32 { let k2 = (l2, n2); if self.same(p, k1, k3, k2) || (!p.cap && (self.same(p, k0, k1, k2) || self.same(p, k0, k3, k2))) { return 0 }
                    r.boxes += 1; let h = self.comb(&j, &jc, &self.diff(p, s0, &g, l3, n3, l2, n2), &self.diff(p, sc, &gc, l3, n3, l2, n2), s0 - sc, d - dc); if h.a > 0.0 { return 1 } if h.b < 0.0 { return -1 } self.quad(p, s0, d, l3, n3, l2, n2, r); 0 };
                let first = test(start); if first <= 0 { let mut n = start - 1; while n >= bot && test(n) <= 0 { n -= 1 } } // lower strands until P2 is above
                if first >= 0 { let mut n = start + 1; /* higher strands until P2 is below */ while n <= top && test(n) >= 0 { n += 1 } } } } }
    }
    /// sign of the level of P2 against its strand on the part of the box where P3 is on its strand: mean value form of diff - lam * phi3 (lam: any number; chosen such that delta drops out)
    fn comb(&self, j: &J, jc: &J, g: &J, gc: &J, hs: Iv, hd: Iv) -> Iv { let lam = Iv::p(g.d.m() / j.d.m()); gc.v - lam * jc.v + (g.s - lam * j.s) * hs + (g.d - lam * j.d) * hd }
    fn quad(&self, p: &Pair, s0: Iv, d0: Iv, l3: usize, n3: i32, l2: usize, n2: i32, r: &mut Out) {
        let mut st = vec![(s0, d0)]; let o = [0.0, p.n1 as f64 + base(p.large, 1), n2 as f64 + base(p.large, 2), n3 as f64 + base(p.large, 3)];
        while let Some((s, d)) = st.pop() { r.boxes += 1;
            let Some(d) = self.tube(p, s, d, l3, n3) else { continue }; let g = self.geo(p, s, d); let xs = |g: &Geo| [Iv::Z, g.d.v, g.x2.v, g.x3.v]; let x = xs(&g); if (1..4).any(|i| self.off_end(p, s, o[i], x[i])) { continue }
            let (sc, dc) = (Iv::p(s.m()), Iv::p(d.m())); let gc = self.geo(p, sc, dc); let h = self.comb(&self.phi3(p, s, &g, l3, n3), &self.phi3(p, sc, &gc, l3, n3), &self.diff(p, s, &g, l3, n3, l2, n2), &self.diff(p, sc, &gc, l3, n3, l2, n2), s - sc, d - dc); if !h.has0() { continue }
            // Krawczyk on a slightly larger box
            let gs = 0.3 * s.wid() + 1e-13; let gd = 0.3 * d.wid() + 1e-15; let mut bx = (Iv::new(s.a - gs, s.b + gs), Iv::new(d.a - gd, d.b + gd)); let mut one = false; let mut none = false; let big = bx;
            if big.1.abs_max() < self.ds { for _ in 0..40 { match self.kraw(p, bx.0, bx.1, l3, n3, l2, n2) { None => break, Some(k) => { if k.0.inside(bx.0) && k.1.inside(bx.1) { one = true } match (k.0.meet(bx.0), k.1.meet(bx.1)) { (Some(a), Some(b)) => { let stop = a.wid() > 0.9 * bx.0.wid() && b.wid() > 0.9 * bx.1.wid(); bx = (a, b); if stop { break } } _ => { none = true; break } } } } } }
            if none { continue }
            if one && bx.0.wid() < 1e-6 && bx.1.wid() < 1e-6 { // exactly one zero in the larger box, and it is in bx (not narrow enough: go on splitting)
                let g = self.geo(p, bx.0, bx.1); let x = xs(&g); if (1..4).any(|i| self.off_end(p, bx.0, o[i], x[i])) || bx.0.b < 0.0 || bx.0.a > (if p.cap { 1.0 } else { self.c.t }) { continue }
                let t: [Iv; 4] = std::array::from_fn(|i| if p.cap { if i == 0 { bx.0 } else { Iv::p(o[i]) + x[i] } } else { bx.0 + (Iv::p(o[i]) + x[i]) });
                let good = (0..4).all(|i| t[i].a > 0.0 && t[i].b < if p.cap && i == 0 { 1.0 } else { self.c.t }) && (p.cap || (1..4).all(|i| (Iv::p(o[i]) + x[i]).b < 0.0));
                if !good { r.und.push(format!("square at an end or with two equal t: {p:?} strands {l3} {n3} {l2} {n2} t {t:?}")); continue }
                let q = |i: usize| -> (f64, f64) { let f = if p.cap && i == 0 { (self.c.e[0] * t[0]).m() } else { self.c.f([p.l0, p.l1, l2, l3][i], t[i]).m() }; let a = if p.cap && i == 0 { 0.0 } else { t[i].m() }; let (s, c) = (a.fract() * 2.0 * std::f64::consts::PI).sin_cos(); ((1.0 + f).sqrt() * c, (1.0 + f).sqrt() * s) };
                let z: Vec<(f64, f64)> = (0..4).map(q).collect(); let (ex, ey) = (z[1].0 - z[0].0, z[1].1 - z[0].1); let err = (z[3].0 - z[0].0 + ey).abs().max((z[3].1 - z[0].1 - ex).abs()).max((z[2].0 - z[1].0 + ey).abs()).max((z[2].1 - z[1].1 - ex).abs()); let wt = t.iter().map(|x| x.wid()).fold(0.0, f64::max); assert!(err < 1e-12 + 20.0 * wt && wt < 1e-6, "a certified square is not one in plain coordinates: {err}, width of the places {wt}");
                let tmax = (if p.cap { 1 } else { 0 }..4).map(|i| t[i].m()).fold(-1.0, f64::max); r.sq.push(Sq { pr: *p, l: [p.l0, p.l1, l2, l3], t, side: ex.hypot(ey), tmax }); continue }
            if s.wid() < 1e-10 { r.und.push(format!("{p:?} strands {l3} {n3} {l2} {n2} s {s:?} delta {d:?} value {h:?}")); continue }
            let m = s.a + 0.4871 * s.wid(); st.push((Iv::new(s.a, m), d)); st.push((Iv::new(m, s.b), d)); }
    }
    fn kraw(&self, p: &Pair, s: Iv, d: Iv, l3: usize, n3: i32, l2: usize, n2: i32) -> Option<(Iv, Iv)> {
        let (sc, dc) = (Iv::p(s.m()), Iv::p(d.m())); let (g, gc) = (self.geo(p, s, d), self.geo(p, sc, dc)); let (a, b) = (self.phi3(p, s, &g, l3, n3), self.diff(p, s, &g, l3, n3, l2, n2)); let (fa, fb) = (self.phi3(p, sc, &gc, l3, n3).v, self.diff(p, sc, &gc, l3, n3, l2, n2).v);
        let (m11, m12, m21, m22) = (a.s.m(), a.d.m(), b.s.m(), b.d.m()); let det = m11 * m22 - m12 * m21; let y = [m22 / det, -m12 / det, -m21 / det, m11 / det]; if y.iter().any(|v| !v.is_finite() || v.abs() > 1e200) { return None } let y = y.map(Iv::p); let one = Iv::p(1.0); let (hs, hd) = (s - sc, d - dc);
        Some((sc - (y[0] * fa + y[1] * fb) + (one - (y[0] * a.s + y[1] * b.s)) * hs - (y[0] * a.d + y[1] * b.d) * hd, dc - (y[2] * fa + y[3] * fb) - (y[2] * a.s + y[3] * b.s) * hs + (one - (y[2] * a.d + y[3] * b.d)) * hd)) }
}
/// TWO CORNERS ON THE CAP C (radii r in [sqrt(1-b0), 1], angle 0; length < h).  The square is small.
/// Opposite corners r < r': the other two have |z|^2 = (r^2 + r'^2)/2 in (1-b0, 1) and angles +-v, v <= atan(h/2 / (1-h)); the one at -v is at t = n - v/2pi, n >= 1, where all levels are > F_1(1 - v/2pi) > 0.
/// Neighbours r < r', side a = r' - r <= h: the other two are (r, +-a), (r', +-a).  Angle negative: level - 1 <= a^2 <= h^2, but the strands there have F >= F_1(1 - v/2pi) > h^2.  Angle positive: let t, t' (t < t') be those of
///   (r', a), (r, a); levels -1: L' = r'^2 - 1 + a^2 > L = r^2 - 1 + a^2.  L' <= a^2 < F_0(t) since t >= atan(a)/2pi, so (r', a) can only be on the inner leg, first turn: L' = F_1(t).  Then L < F_1(t) < F_1(t'): (r, a) is below all strands.
fn two_on_cap(c: &Rib) -> bool {
    let b0 = -c.e[0]; let h = (Iv::p(1.0) - (Iv::p(1.0) - b0).root()).b; if !(h < 0.05) { return false } let v = (h / (1.0 - h) / 6.28).next_up(); let hh = (h * h).next_up();
    let behind = c.t < 1.0 - v || c.f(1, Iv::new((1.0 - v).next_down(), 1.0)).a > hh; // the least level at angles just below 0
    let rise = c.df(0, Iv::new(0.0, h)).a; behind && rise > 0.0 && (Iv::p(rise) * (Iv::p(1.0) - Iv::p(h).sq()) / pi2()).a > h && c.df(1, Iv::new(0.0, 1.0)).a > 0.0 }

fn census(k: &Ck, th: usize) -> Out {
    let c = k.c; let mut jobs: Vec<(Pair, Iv)> = vec![]; let tn = c.t.ceil() as i32;
    for large in [false, true] { for l1 in 0..c.legs {
        for l0 in 0..c.legs { for m in (0..tn).rev() { let s = Iv::new(m as f64, (m as f64 + 1.0).min(c.t)); for n1 in -(m + 2)..=0 { jobs.push((Pair { cap: false, large, l0, l1, n1 }, s)) } } }
        if c.cap { for n1 in 0..=tn + 1 { jobs.push((Pair { cap: true, large, l0: 0, l1, n1 }, Iv::new(0.0, 1.0))) } } } }
    let next = AtomicUsize::new(0); let parts: Vec<Out> = std::thread::scope(|q| { let h: Vec<_> = (0..th).map(|_| q.spawn(|| { let mut r = Out::default(); loop { let i = next.fetch_add(1, Ordering::Relaxed); if i >= jobs.len() { return r } k.pair(&jobs[i].0, jobs[i].1, &mut r); if r.und.len() > 5000 { r.und.push("STOPPED: too many undecided places".into()); next.store(jobs.len(), Ordering::Relaxed); return r } } })).collect(); h.into_iter().map(|x| x.join().expect("thread")).collect() });
    let mut r = Out::default(); for p in parts { r.sq.extend(p.sq); r.und.extend(p.und); r.triples += p.triples; r.boxes += p.boxes; }
    r.sq.sort_by(|a, b| a.tmax.partial_cmp(&b.tmax).unwrap()); let mut v: Vec<Sq> = vec![]; // the same zero can be found from two neighbouring boxes
    for q in r.sq { if !v.iter().rev().take_while(|w| q.tmax - w.tmax < 1e-6).any(|w| w.l == q.l && w.pr.cap == q.pr.cap && w.pr.large == q.pr.large && (0..4).all(|i| w.t[i].meet(q.t[i]).is_some())) { v.push(q) } } r.sq = v; r
}
fn report(c: &Rib, th: usize, show: usize) -> Option<(Out, bool)> {
    println!("  {}", c.name); let k = match Ck::new(c) { Ok(k) => k, Err(e) => { println!("    REFUSED: {e}"); return None } }; for l in &k.log { println!("    {l}") } let em = k.embedded(); let r = census(&k, th);
    println!("    embedded: {em}; {} squares ({} small, {} large, {} with a corner on the cap), {} undecided; {} triples of strands, {} boxes", r.sq.len(), r.sq.iter().filter(|s| !s.pr.large).count(), r.sq.iter().filter(|s| s.pr.large).count(), r.sq.iter().filter(|s| s.pr.cap).count(), r.und.len(), r.triples, r.boxes);
    for s in r.sq.iter().take(show) { let nm = |i: usize| if s.pr.cap && i == 0 { format!("cap({:.4})", s.t[0].m()) } else { format!("{}{:.5}", ["O", "I"][s.l[i]], s.t[i].m()) }; println!("    SQ {} side {:.5e} tmax {:.7} corners {} {} {} {}", if s.pr.large { "large" } else { "small" }, s.side, s.tmax, nm(0), nm(1), nm(2), nm(3)) }
    for u in r.und.iter().take(5) { println!("    undecided {u}") } Some((r, em)) }

// ---------------------------------------------------------------- floating-point search for the tests: plain equations in the four unknown places
struct Rnd(u64);
impl Rnd { fn f(&mut self) -> f64 { self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((self.0 >> 20) as f64) / (1u64 << 44) as f64 } fn i(&mut self, n: usize) -> usize { ((self.f() * n as f64) as usize).min(n - 1) } }
fn plain(c: &Rib, l: usize, t: f64) -> [f64; 4] { let tp = 2.0 * std::f64::consts::PI; let (f, df, a, da) = if l == 2 { (c.e[0].m() * t, c.e[0].m(), 0.0, 0.0) } else { (c.ff(l, t), c.df(l, Iv::p(t)).m(), t.fract() * tp, tp) }; let r = (1.0 + f).max(0.1).sqrt(); let dr = df / (2.0 * r); let (s, k) = a.sin_cos(); [r * k, r * s, dr * k - r * s * da, dr * s + r * k * da] }
fn search(c: &Rib, n: usize, seed: u64) -> Vec<[[f64; 2]; 4]> {
    let mut g = Rnd(seed); let mut v: Vec<[[f64; 2]; 4]> = vec![]; let tn = c.t.ceil() as usize;
    'a: for _ in 0..n { let big = g.i(2) == 1; let a = g.f(); let mut l = [0; 4]; let mut t = [0.0; 4]; for j in 0..4 { if c.cap && g.i(10) == 0 { l[j] = 2; t[j] = g.f() } else { l[j] = g.i(c.legs); t[j] = (a + g.i(tn) as f64 + if big { 0.25 * j as f64 } else { 0.02 * (g.f() - 0.5) }).clamp(0.0, c.t) } }
        let mut small_step = false; for _ in 0..25 { let p: [[f64; 4]; 4] = std::array::from_fn(|j| plain(c, l[j], t[j])); // P3 - P0 - i(P1 - P0) = 0, P2 - P1 - i(P1 - P0) = 0
            let mut m = [[-p[0][2] - p[0][3], p[1][3], 0.0, p[3][2], -(p[3][0] - p[0][0] + p[1][1] - p[0][1])], [-p[0][3] + p[0][2], -p[1][2], 0.0, p[3][3], -(p[3][1] - p[0][1] - p[1][0] + p[0][0])], [-p[0][3], -p[1][2] + p[1][3], p[2][2], 0.0, -(p[2][0] - p[1][0] + p[1][1] - p[0][1])], [p[0][2], -p[1][3] - p[1][2], p[2][3], 0.0, -(p[2][1] - p[1][1] - p[1][0] + p[0][0])]];
            for i in 0..4 { let mut b = i; for k in i..4 { if m[k][i].abs() > m[b][i].abs() { b = k } } m.swap(i, b); if m[i][i].abs() < 1e-13 { continue 'a } for k in 0..4 { if k != i { let f = m[k][i] / m[i][i]; for q in i..5 { let x = m[i][q]; m[k][q] -= f * x } } } }
            let mut mx = 0.0f64; for i in 0..4 { let d = m[i][4] / m[i][i]; if d.abs() > 0.5 && l[i] < 2 || d.abs() > 50.0 { continue 'a } t[i] += d; if t[i] < -2.0 || t[i] > c.t + 2.0 { continue 'a } mx = mx.max(d.abs()) } if mx < 1e-10 { small_step = true; break } }
        if !small_step || (0..4).any(|i| t[i] < 0.0 || t[i] > if l[i] == 2 { 1.0 } else { c.t }) { continue } let z: [[f64; 2]; 4] = std::array::from_fn(|j| { let p = plain(c, l[j], t[j]); [p[0], p[1]] }); if (z[0][0] - z[1][0]).hypot(z[0][1] - z[1][1]) < 1e-6 { continue }
        if !v.iter().any(|w| alike(w, &z)) { v.push(z) } } v }
fn alike(a: &[[f64; 2]; 4], b: &[[f64; 2]; 4]) -> bool { (0..4).any(|k| (0..4).all(|j| (a[(j + k) % 4][0] - b[j][0]).hypot(a[(j + k) % 4][1] - b[j][1]) < 1e-7)) }
fn die(s: &str) -> ! { println!("VALIDATION FAILED: {s}"); std::process::exit(1) }
fn validate(th: usize) {
    println!("VALIDATION");
    // kernel: values known in closed form
    let pi = Iv::new(std::f64::consts::PI, std::f64::consts::PI.next_up()); let (s, c) = sc(pi * Iv::p(1.0) / Iv::p(6.0)); let h = Iv::p(3.0).root() * Iv::p(0.5); if s.meet(Iv::p(0.5)).is_none() || (Iv::p(1.0) - c).meet(h).is_none() || s.wid() > 1e-14 { die("sin") }
    let (s, c) = sc(pi); if !s.has0() || !(c.a <= 2.0 && c.b >= 2.0) || s.wid() > 1e-12 { die("sin pi") } let m = (at(Iv::p(1.0) / Iv::p(18.0)) * Iv::p(12.0) + at(Iv::p(1.0) / Iv::p(57.0)) * Iv::p(8.0) - at(Iv::p(1.0) / Iv::p(239.0)) * Iv::p(5.0)) * Iv::p(4.0); if m.meet(pi).is_none() || m.wid() > 1e-13 { die("atan") } println!("  kernel: sin(pi/6), cos(pi/6), sin(pi), cos(pi) and Gauss' formula 48 atan(1/18) + 32 atan(1/57) - 20 atan(1/239) = pi: contained; width {:.1e}", m.wid());
    // geometry: the levels and angles of P2, P3 against plain coordinates
    let c = Rib::new(0.01, 1e-4, [1e-3, 1e-5, 1e-6], 8.0, 2, true); let k = Ck::new(&c).unwrap_or_else(|e| die(&e)); let mut g = Rnd(5); let mut worst = 0.0f64; for i in 0..4000 { let p = Pair { cap: i % 4 == 0, large: i % 2 == 1, l0: g.i(2), l1: g.i(2), n1: if i % 4 == 0 { 3 } else { -(g.i(3) as i32) } }; let s = if p.cap { g.f() } else { 3.0 + 4.0 * g.f() }; let d = 0.01 * (g.f() - 0.5); let q = k.geo(&p, Iv::p(s), Iv::p(d));
        let t1 = if p.cap { 0.0 } else { s } + p.n1 as f64 + base(p.large, 1) + d; let (a, b) = (plain(&c, if p.cap { 2 } else { p.l0 }, s), plain(&c, p.l1, t1)); let (ex, ey) = (b[0] - a[0], b[1] - a[1]); let f1 = c.ff(p.l1, t1);
        for (x, y, lv, th) in [(a[0] - ey, a[1] + ex, q.f0.v + q.e.v, base(p.large, 3) + q.x3.v.m()), (b[0] - ey, b[1] + ex, Iv::p(f1) + q.e.v, base(p.large, 2) + q.x2.v.m())] { let e1 = (x * x + y * y - 1.0 - lv.m()).abs(); let u = y.atan2(x) / (2.0 * std::f64::consts::PI) - th - if p.cap { 0.0 } else { s }; worst = worst.max(e1).max((u - u.round()).abs()) } } println!("  geometry: 8000 corners against plain coordinates, largest difference {worst:.1e}"); if worst > 1e-13 { die("geometry") }
    let zero = |n: &str, c: Rib| { println!("  gate {n}: known 0"); match report(&c, th, 0) { Some((r, _)) if r.sq.is_empty() && r.und.is_empty() => {} _ => die(n) } };
    zero("(a) one leg |z|^2 = 1 + Dt", Rib::new(0.02, 0.0, [0.0; 3], 6.5, 1, false)); zero("(a) one leg, longer", Rib::new(0.005, 0.0, [0.0; 3], 20.3, 1, false)); zero("(b) Fermat's double spiral, D = 1/64", Rib::new(0.015625, 0.0, [0.0078125, 0.0, 0.0], 8.5, 2, false));
    for (d, phi, b, t) in [(0.01, 0.0, [1e-4, 0.0, 0.0], 6.0), (0.03, 0.0, [0.004, 0.0008, 0.0], 4.3), (0.02, 0.0005, [0.003, 0.003, -0.0002], 5.5)] { println!("  gate (c): a ribbon with squares, against a floating search with plain equations"); let c = Rib::new(d, phi, b, t, 2, true); let Some((r, _)) = report(&c, th, 1) else { die("(c)") }; if r.sq.is_empty() || !r.und.is_empty() { die("(c)") }
        let v: Vec<[[f64; 2]; 4]> = std::thread::scope(|q| { let h: Vec<_> = (0..th).map(|i| { let c = &c; q.spawn(move || search(c, 4_000_000 / th, 991 + 7 * i as u64)) }).collect(); let mut v: Vec<[[f64; 2]; 4]> = vec![]; for x in h { for z in x.join().unwrap() { if !v.iter().any(|w| alike(w, &z)) { v.push(z) } } } v });
        let w: Vec<[[f64; 2]; 4]> = r.sq.iter().map(|s| std::array::from_fn(|j| { let p = plain(&c, if s.pr.cap && j == 0 { 2 } else { s.l[j] }, s.t[j].m()); [p[0], p[1]] })).collect(); let miss = v.iter().filter(|z| !w.iter().any(|y| alike(z, y))).count(); let not = w.iter().filter(|z| !v.iter().any(|y| alike(z, y))).count(); let dup = (0..w.len()).filter(|&i| (0..i).any(|j| alike(&w[i], &w[j]))).count();
        println!("    floating search: {} squares; missing in the count: {miss}; not found by the search: {not}; counted twice: {dup}", v.len()); if miss > 0 || dup > 0 { die("(c) search") } }
    println!("VALIDATION PASSED\n");
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let get = |k: &str, d: f64| -> f64 { a.iter().position(|x| x == k).map_or(d, |i| a[i + 1].parse().expect("number")) }; let th = get("-th", 10.0) as usize; let t0 = std::time::Instant::now();
    if !a.iter().any(|x| x == "-noval") { validate(th) } else { println!("validation left out (-noval)") }
    if a.iter().any(|x| x == "-t") { let t1 = std::time::Instant::now(); report(&Rib::new(get("-d", 0.0), get("-phi", 0.0), [get("-b0", 0.0), get("-b1", 0.0), get("-b2", 0.0)], get("-t", 1.0), 2, true), th, get("-show", 10.0) as usize); println!("time {:.1} s for the ribbon", t1.elapsed().as_secs_f64()) }
    println!("time {:.1} s", t0.elapsed().as_secs_f64());
}
