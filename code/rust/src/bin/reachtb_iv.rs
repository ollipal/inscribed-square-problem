// reachtb_iv.rs: certified f64 interval arithmetic, a module of reachtx_tip.rs, which includes it with
// #[path = "reachtb_iv.rs"] mod iv;  Run on its own, it prints its self-test.
//
// ln and the argument function are new. IEEE +, -, *, /, sqrt are correctly rounded, so widening every result by one
// ulp outward (next_down / next_up) gives a proved enclosure. sin, cos, atan and ln are NOT taken from libm: they are
// Taylor / atanh series evaluated in this arithmetic with rigorous remainders (sin, cos after reduction by an enclosure
// of pi/2: FRAC_PI_2 < pi/2 < next_up(FRAC_PI_2)). libm is used only to propose reduction indices and in the
// self-test's sanity comparison.
#![allow(dead_code)]

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct I {
    pub lo: f64,
    pub hi: f64,
}

#[inline]
pub fn dn(x: f64) -> f64 {
    x.next_down()
}
#[inline]
pub fn up(x: f64) -> f64 {
    x.next_up()
}

impl I {
    pub const fn new(lo: f64, hi: f64) -> I {
        I { lo, hi }
    }
    pub fn pt(x: f64) -> I {
        I { lo: x, hi: x }
    }
    pub fn add(self, o: I) -> I {
        I { lo: dn(self.lo + o.lo), hi: up(self.hi + o.hi) }
    }
    pub fn sub(self, o: I) -> I {
        I { lo: dn(self.lo - o.hi), hi: up(self.hi - o.lo) }
    }
    pub fn neg(self) -> I {
        I { lo: -self.hi, hi: -self.lo }
    }
    pub fn mul(self, o: I) -> I {
        let c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        let mn = c.iter().cloned().fold(f64::INFINITY, f64::min);
        let mx = c.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        I { lo: dn(mn), hi: up(mx) }
    }
    pub fn scale(self, k: f64) -> I {
        self.mul(I::pt(k))
    }
    pub fn div(self, o: I) -> I {
        assert!(o.lo > 0.0 || o.hi < 0.0, "I::div by an interval containing 0");
        let c = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi];
        let mn = c.iter().cloned().fold(f64::INFINITY, f64::min);
        let mx = c.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        I { lo: dn(mn), hi: up(mx) }
    }
    pub fn sqr(self) -> I {
        if self.lo >= 0.0 {
            I { lo: dn(self.lo * self.lo), hi: up(self.hi * self.hi) }
        } else if self.hi <= 0.0 {
            I { lo: dn(self.hi * self.hi), hi: up(self.lo * self.lo) }
        } else {
            I { lo: 0.0, hi: up(self.lo.abs().max(self.hi.abs()).powi(2)) }
        }
    }
    /// square root of a quantity known to be >= 0; a lower end below 0 (outward rounding) is clamped to 0
    pub fn sqrt(self) -> I {
        assert!(self.hi >= 0.0);
        let lo = self.lo.max(0.0);
        I { lo: dn(lo.sqrt()).max(0.0), hi: up(self.hi.sqrt()) }
    }
    pub fn hull(self, o: I) -> I {
        I { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }
    pub fn meet(self, o: I) -> Option<I> {
        let lo = self.lo.max(o.lo);
        let hi = self.hi.min(o.hi);
        if lo <= hi { Some(I { lo, hi }) } else { None }
    }
    pub fn contains0(self) -> bool {
        self.lo <= 0.0 && 0.0 <= self.hi
    }
    pub fn contains(self, x: f64) -> bool {
        self.lo <= x && x <= self.hi
    }
    pub fn mid(self) -> f64 {
        0.5 * self.lo + 0.5 * self.hi
    }
    pub fn w(self) -> f64 {
        self.hi - self.lo
    }
    pub fn mag(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    pub fn abs(self) -> I {
        if self.lo >= 0.0 {
            self
        } else if self.hi <= 0.0 {
            self.neg()
        } else {
            I { lo: 0.0, hi: self.hi.max(-self.lo) }
        }
    }
    pub fn subset_interior(self, o: I) -> bool {
        o.lo < self.lo && self.hi < o.hi
    }
    pub fn pos(self) -> bool {
        self.lo > 0.0
    }
    pub fn negv(self) -> bool {
        self.hi < 0.0
    }
}

pub fn pi() -> I {
    I::new(std::f64::consts::PI, std::f64::consts::PI.next_up())
}
pub fn half_pi() -> I {
    I::new(std::f64::consts::FRAC_PI_2, std::f64::consts::FRAC_PI_2.next_up())
}
pub fn two_pi() -> I {
    I::new(2.0 * std::f64::consts::PI, (2.0 * std::f64::consts::PI).next_up())
}

/// sin and cos of a reduced argument r, |r| <= 0.8, by Taylor series with remainder
fn sincos_small(r: I) -> (I, I) {
    let m = r.lo.abs().max(r.hi.abs());
    assert!(m <= 0.8);
    let r2 = r.sqr();
    let nmax = 12;
    let mut s = I::pt(0.0);
    let mut c = I::pt(0.0);
    let mut term_c = I::pt(1.0);
    let mut term_s = r;
    for n in 0..=nmax {
        if n % 2 == 0 {
            c = c.add(term_c);
            s = s.add(term_s);
        } else {
            c = c.sub(term_c);
            s = s.sub(term_s);
        }
        let k = (2 * n + 1) as f64;
        let k2 = (2 * n + 2) as f64;
        let k3 = (2 * n + 3) as f64;
        term_c = term_c.mul(r2).div(I::pt(k * k2));
        term_s = term_s.mul(r2).div(I::pt(k2 * k3));
    }
    let rc = term_c.abs().hi;
    let rs = term_s.abs().hi;
    (s.add(I::new(-rs, rs)), c.add(I::new(-rc, rc)))
}

/// enclosures of sin(x), cos(x) at a point x (|x| < 1e6)
pub fn sincos_pt(x: f64) -> (I, I) {
    let k = (x / std::f64::consts::FRAC_PI_2).round();
    let r = I::pt(x).sub(half_pi().scale(k));
    let (s, c) = sincos_small(r);
    match (k as i64).rem_euclid(4) {
        0 => (s, c),
        1 => (c, s.neg()),
        2 => (s.neg(), c.neg()),
        _ => (c.neg(), s),
    }
}

/// enclosures of the ranges of sin and cos over the interval x
pub fn sincos(x: I) -> (I, I) {
    if x.w() > 6.0 {
        return (I::new(-1.0, 1.0), I::new(-1.0, 1.0));
    }
    let (s0, c0) = sincos_pt(x.lo);
    let (s1, c1) = sincos_pt(x.hi);
    let mut s = s0.hull(s1);
    let mut c = c0.hull(c1);
    let hp = std::f64::consts::FRAC_PI_2;
    let q0 = (x.lo / hp).floor() as i64 - 1;
    let q1 = (x.hi / hp).ceil() as i64 + 1;
    for q in q0..=q1 {
        let pq = half_pi().scale(q as f64);
        if pq.hi >= x.lo && pq.lo <= x.hi {
            match q.rem_euclid(4) {
                0 => c.hi = 1.0,
                1 => s.hi = 1.0,
                2 => c.lo = -1.0,
                _ => s.lo = -1.0,
            }
        }
    }
    s.lo = s.lo.max(-1.0);
    s.hi = s.hi.min(1.0);
    c.lo = c.lo.max(-1.0);
    c.hi = c.hi.min(1.0);
    (s, c)
}

/// atan of an interval u with 0 <= u <= 0.5 (alternating series with remainder)
fn atan_small(u: I) -> I {
    assert!(u.lo >= 0.0 && u.hi <= 0.5);
    let u2 = u.sqr();
    let mut term = u;
    let mut s = I::pt(0.0);
    for n in 0..40 {
        let t = term.div(I::pt((2 * n + 1) as f64));
        s = if n % 2 == 0 { s.add(t) } else { s.sub(t) };
        term = term.mul(u2);
    }
    let r = term.hi / 81.0;
    s.add(I::new(-r.next_up(), r.next_up()))
}
/// atan at a point (enclosure)
pub fn atan_pt(x: f64) -> I {
    if x < 0.0 {
        return atan_pt(-x).neg();
    }
    if x <= 0.5 {
        return atan_small(I::pt(x));
    }
    if x <= 1.0 {
        let v = I::pt(x).div(I::pt(1.0).add(I::pt(1.0).add(I::pt(x).sqr()).sqrt()));
        let v = I::new(v.lo.max(0.0), v.hi.min(0.5));
        return atan_small(v).scale(2.0);
    }
    let inv = I::pt(1.0).div(I::pt(x));
    let a = atan_pt(inv.lo).hull(atan_pt(inv.hi));
    half_pi().sub(a)
}
/// atan over an interval (monotone)
pub fn atan(u: I) -> I {
    I::new(atan_pt(u.lo).lo, atan_pt(u.hi).hi)
}

/// the argument of re + i im for re > 0 (values in (-pi/2, pi/2)); None if re is not certified positive
pub fn arg_right(re: I, im: I) -> Option<I> {
    if re.lo <= 0.0 {
        return None;
    }
    Some(atan(im.div(re)))
}

/// atanh(s) = sum s^(2n+1)/(2n+1) for |s| <= smax < 1, n < nt; remainder <= smax^(2 nt + 1) / ((2 nt + 1)(1 - smax^2))
fn atanh_ser(s: I, nt: usize) -> I {
    let smax = s.mag();
    assert!(smax < 0.5);
    let s2 = s.sqr();
    let mut term = s;
    let mut acc = I::pt(0.0);
    for n in 0..nt {
        acc = acc.add(term.div(I::pt((2 * n + 1) as f64)));
        term = term.mul(s2);
    }
    let tail = I::pt(term.mag()).div(I::pt((2 * nt + 1) as f64).mul(I::pt(1.0).sub(I::pt(smax).sqr()))).hi;
    acc.add(I::new(-tail, tail))
}
/// ln 2 = 2 atanh(1/3)
pub fn ln2() -> I {
    static L2: std::sync::OnceLock<I> = std::sync::OnceLock::new();
    *L2.get_or_init(|| {
        let third = I::pt(1.0).div(I::pt(3.0));
        atanh_ser(third, 34).scale(2.0)
    })
}
/// ln at a point x > 0: x = 2^k m, m in [0.7, 1.42], ln x = k ln 2 + 2 atanh((m - 1)/(m + 1)), |s| <= 0.18
pub fn ln_pt(x: f64) -> I {
    assert!(x > 0.0 && x.is_finite());
    let mut k = x.log2().floor() as i32; // proposal only; the scaling below is exact
    let mut m = x / 2f64.powi(k);
    while m > 1.42 {
        m /= 2.0;
        k += 1;
    }
    while m < 0.7 {
        m *= 2.0;
        k -= 1;
    }
    assert!(m * 2f64.powi(k) == x);
    let mi = I::pt(m);
    let s = mi.sub(I::pt(1.0)).div(mi.add(I::pt(1.0)));
    ln2().scale(k as f64).add(atanh_ser(s, 16).scale(2.0))
}
/// ln over an interval (monotone)
pub fn ln(x: I) -> I {
    assert!(x.lo > 0.0);
    I::new(ln_pt(x.lo).lo, ln_pt(x.hi).hi)
}

/// self-test, printed by every program that uses this module; returns false on failure
pub fn selftest() -> bool {
    let mut ok = true;
    let mut seed = 977u64;
    let mut rnd = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((seed >> 11) as f64) / ((1u64 << 53) as f64)
    };
    let mut good = true;
    for _ in 0..3000 {
        let x = 260.0 * rnd() - 4.0;
        let (s, c) = sincos_pt(x);
        good &= s.contains(x.sin()) && c.contains(x.cos()) && s.w() < 1e-12 && c.w() < 1e-12;
        let u = 6.0 * rnd() - 3.0;
        let a = atan_pt(u);
        good &= a.contains(u.atan()) && a.w() < 1e-13;
        let y = 200.0 * rnd() + 1e-3;
        let l = ln_pt(y);
        good &= l.contains(y.ln()) && l.w() < 1e-12;
    }
    let l2 = ln2();
    let neg = !l2.contains(0.6931) && l2.contains(std::f64::consts::LN_2);
    let (s1, _) = sincos_pt(1.0);
    let neg2 = !s1.contains(0.84147);
    let le = ln_pt(std::f64::consts::E);
    let one = le.contains(1.0) && le.w() < 1e-13;
    let pass = good && neg && neg2 && one;
    if !pass {
        println!("  self-test parts: points {} ln2-negative {} sin-negative {} ln(e) {:?}", good, neg, neg2, le);
    }
    println!(
        "  {} IV self-test: sin, cos, atan, ln enclosures contain libm values at 3000 points (sanity) with width < 1e-12; ln(e) contains 1; NEGATIVE: ln 2 excludes 0.6931, sin 1 excludes 0.84147",
        if pass { "PASS" } else { "FAIL" }
    );
    ok &= pass;
    ok
}

#[allow(dead_code)]
fn main() {
    println!("reachtb_iv self-test");
    if !selftest() {
        println!("ABORT: self-test failed");
        std::process::exit(1);
    }
}
