//! wideannulus: exact proofs about polygons in annuli (paper "Inscribed squares can be small", Appendix C).
//!
//!   wideannulus fam FILE          a family of polygons with vertices m p_i + d_i (integers), for ALL REAL m >= M:
//!                                 simple; a disc of radius r m + r' about the centre misses the polygon and its centre is inside;
//!                                 all points are within R m + R' of the centre; every inscribed square has side^2 < S2;
//!                                 and which squares there are
//!   wideannulus at FILE m1 m2 ..  single members of the family (m rational): all inscribed squares
//!   wideannulus poly FILE         one polygon: all inscribed squares, ratios of radii (first line the centre, then the vertices)
//!
//! FILE of a family: "v px py dx dy" (vertex), "c cx cy ex ey" (centre m c + e), "r a b" (inner radius a m + b), "R A B" (outer),
//! "D A B" (optional, diameter < A m + B), "S2 n" (bound for side^2), "M n". '#' starts a comment.
//!
//! Only integers and rational numbers are used; decimals are printed with the direction of rounding. Every run begins with tests on
//! known answers, among them cases that must fail, and stops if one of them is wrong. What is not proved is listed, and the exit code is 1.
//!
//! Method. The square has the corners A=z+w, B=z+iw, C=z-w, D=z-iw (counterclockwise), side^2 = 2|w|^2. For each of the n^4 choices of a
//! side for each corner, "corner on the line of its side" gives four linear equations for (z, w), whose coefficients are polynomials in m.
//!   Determinant not identically 0: Cramer's rule. For all real m >= M the determinant is shown to be non-zero and either a corner to be
//!     outside its side or the square to be small.
//!   Determinant identically 0: the solutions with corners on the sides form a convex polytope, and side^2 is largest at an extreme point.
//!     All extreme points are found from four independent ones among the 4 equations and the 8 ends of sides.
//! Signs of polynomials for all real m on an interval are decided by Sturm sequences.
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type Z = BigInt;
pub type Q = BigRational;
pub type P = Vec<Z>; // coefficients, lowest first, no trailing zeros
pub fn z(x: i64) -> Z {
    Z::from(x)
}
pub fn trim(mut a: P) -> P {
    while a.last().map_or(false, |x| x.is_zero()) {
        a.pop();
    }
    a
}
pub fn k(x: &Z) -> P {
    trim(vec![x.clone()])
}
pub fn add(a: &P, b: &P) -> P {
    let n = a.len().max(b.len());
    trim(
        (0..n)
            .map(|i| match (a.get(i), b.get(i)) {
                (Some(x), Some(y)) => x + y,
                (Some(x), None) => x.clone(),
                (None, Some(y)) => y.clone(),
                _ => Z::zero(),
            })
            .collect(),
    )
}
pub fn neg(a: &P) -> P {
    a.iter().map(|x| -x).collect()
}
pub fn sub(a: &P, b: &P) -> P {
    add(a, &neg(b))
}
pub fn mul(a: &P, b: &P) -> P {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut r = vec![Z::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            r[i + j] += x * y;
        }
    }
    trim(r)
}
/// sign of p at a rational point (homogenised, denominators are positive)
pub fn sgn(p: &P, x: &Q) -> i32 {
    let (n, d) = (x.numer(), x.denom());
    let mut s = Z::zero();
    let mut dp = Z::one();
    for c in p.iter().rev() {
        s = s * n + c * &dp;
        dp *= d;
    }
    match s.sign() {
        Sign::Plus => 1,
        Sign::Minus => -1,
        _ => 0,
    }
}
fn prim(p: P) -> P {
    let g = p.iter().fold(Z::zero(), |g, c| g.gcd(c));
    if g.is_zero() || g.is_one() { p } else { p.iter().map(|c| c / &g).collect() }
}
/// Sturm chain of p; each step is -remainder times a positive number
pub fn sturm(p: &P) -> Vec<P> {
    let d: P = trim(p.iter().enumerate().skip(1).map(|(i, c)| c * z(i as i64)).collect());
    let mut ch = vec![prim(p.clone())];
    if d.is_empty() {
        return ch;
    }
    ch.push(prim(d));
    loop {
        let (a, b) = (&ch[ch.len() - 2], &ch[ch.len() - 1]);
        if b.len() == 1 {
            return ch;
        }
        let mut r = a.clone();
        let lb = b.last().unwrap().clone();
        let al = lb.abs();
        let s = lb.signum();
        while r.len() >= b.len() {
            let sh = r.len() - b.len();
            let q = r.last().unwrap() * &s;
            for c in r.iter_mut() {
                *c *= &al;
            }
            for (i, c) in b.iter().enumerate() {
                r[i + sh] -= &q * c;
            }
            assert!(r.last().unwrap().is_zero());
            r = trim(r);
        }
        if r.is_empty() {
            return ch;
        }
        let r = prim(neg(&r));
        ch.push(r);
    }
}
fn var(s: impl Iterator<Item = i32>) -> usize {
    let mut l = 0;
    let mut n = 0;
    for x in s {
        if x != 0 {
            if l != 0 && x != l {
                n += 1
            }
            l = x;
        }
    }
    n
}
/// number of distinct real roots in (a, b] (b = None: (a, inf)); requires p(a) != 0
pub fn roots(p: &P, a: &Q, b: Option<&Q>) -> usize {
    let c = sturm(p);
    let va = var(c.iter().map(|q| sgn(q, a)));
    let vb = match b {
        Some(b) => var(c.iter().map(|q| sgn(q, b))),
        None => var(c.iter().map(|q| if q.last().unwrap().is_positive() { 1 } else { -1 })),
    };
    va - vb
}
/// p > 0 on [a, b] (or [a, inf)): exact decision
pub fn positive(p: &P, a: &Q, b: Option<&Q>) -> bool {
    if p.is_empty() || sgn(p, a) <= 0 {
        return false;
    }
    match b {
        Some(b) => {
            if sgn(p, b) <= 0 {
                return false;
            }
        }
        None => {
            if !p.last().unwrap().is_positive() {
                return false;
            }
        }
    }
    p.len() == 1 || roots(p, a, b) == 0
}
/// for every real m >= m0 (closed half-line) some conjunction holds strictly. Bisection; false = not proved.
pub fn covered(alts: &[Vec<P>], a: &Q, b: Option<&Q>, depth: u32) -> bool {
    if alts.iter().any(|c| c.iter().all(|p| positive(p, a, b))) {
        return true;
    }
    if depth == 0 || !alts.iter().any(|c| c.iter().all(|p| sgn(p, a) > 0)) {
        return false;
    }
    if let Some(b) = b {
        if !alts.iter().any(|c| c.iter().all(|p| sgn(p, b) > 0)) {
            return false;
        }
    }
    let two = Q::from_integer(z(2));
    let mid = match b {
        None => a * &two + Q::one(),
        Some(b) => (a + b) / two,
    };
    covered(alts, a, Some(&mid), depth - 1) && covered(alts, &mid, b, depth - 1)
}
pub type V = (P, P);
pub fn vsub(a: &V, b: &V) -> V {
    (sub(&a.0, &b.0), sub(&a.1, &b.1))
}
pub fn dot(a: &V, b: &V) -> P {
    add(&mul(&a.0, &b.0), &mul(&a.1, &b.1))
}
pub fn cross(a: &V, b: &V) -> P {
    sub(&mul(&a.0, &b.1), &mul(&a.1, &b.0))
}
type Row = [P; 5]; // coefficients of zx, zy, wx, wy ; right side
/// the row "u . corner_k = r"
fn row(kk: usize, u: &V, r: P) -> Row {
    let (x, y) = (u.0.clone(), u.1.clone());
    let (a, b) = match kk {
        0 => (x.clone(), y.clone()),
        1 => (y.clone(), neg(&x)),
        2 => (neg(&x), neg(&y)),
        _ => (neg(&y), x.clone()),
    };
    [x, y, a, b, r]
}
const PR: [(usize, usize); 10] = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)];
type Min = [P; 10];
fn pi(a: usize, b: usize) -> usize {
    PR.iter().position(|x| *x == (a, b)).unwrap()
}
fn minors(a: &Row, b: &Row) -> Min {
    std::array::from_fn(|i| {
        let (p, q) = PR[i];
        sub(&mul(&a[p], &b[q]), &mul(&a[q], &b[p]))
    })
}
/// determinant of the 4 columns c (increasing) by Laplace expansion along rows 1,2 | 3,4
fn det4(m: &Min, n: &Min, c: [usize; 4]) -> P {
    let g = |a: usize, b: usize, d: usize, e: usize| mul(&m[pi(c[a], c[b])], &n[pi(c[d], c[e])]);
    let p = add(&add(&g(0, 1, 2, 3), &g(0, 3, 1, 2)), &add(&g(1, 2, 0, 3), &g(2, 3, 0, 1)));
    sub(&p, &add(&g(0, 2, 1, 3), &g(1, 3, 0, 2)))
}
/// Cramer: (det, [N0..N3]) with unknown j = N_j / det
fn cramer(m: &Min, n: &Min) -> (P, [P; 4]) {
    let d = det4(m, n, [0, 1, 2, 3]); // column j replaced by column 4, then moved to the end: sign (-1)^(3-j)
    let n3 = det4(m, n, [0, 1, 2, 4]);
    let n2 = neg(&det4(m, n, [0, 1, 3, 4]));
    let n1 = det4(m, n, [0, 2, 3, 4]);
    let n0 = neg(&det4(m, n, [1, 2, 3, 4]));
    (d, [n0, n1, n2, n3])
}
fn corners(n: &[P; 4]) -> [V; 4] {
    let [a, b, c, d] = n;
    [(add(a, c), add(b, d)), (sub(a, d), add(b, c)), (sub(a, c), sub(b, d)), (add(a, d), sub(b, c))]
}
pub struct Poly {
    pub v: Vec<V>,
    pub d: Vec<V>,
}
impl Poly {
    pub fn new(v: Vec<V>) -> Poly {
        let n = v.len();
        let d = (0..n).map(|i| vsub(&v[(i + 1) % n], &v[i])).collect();
        Poly { v, d }
    }
}
/// all rows of a polygon: line[k][e], start[k][e], end[k][e], and the minors of line rows for corners (A,B) and (C,D)
pub struct Sys {
    n: usize,
    line: Vec<Vec<Row>>,
    st: Vec<Vec<Row>>,
    en: Vec<Vec<Row>>,
    ab: Vec<Vec<Min>>,
    cd: Vec<Vec<Min>>,
}
impl Sys {
    pub fn new(p: &Poly) -> Sys {
        let n = p.v.len();
        let nn = |e: usize| (neg(&p.d[e].1), p.d[e].0.clone());
        let line: Vec<Vec<Row>> = (0..4)
            .map(|c| {
                (0..n)
                    .map(|e| {
                        let u = nn(e);
                        let r = dot(&u, &p.v[e]);
                        row(c, &u, r)
                    })
                    .collect()
            })
            .collect();
        let st = (0..4).map(|c| (0..n).map(|e| row(c, &p.d[e], dot(&p.d[e], &p.v[e]))).collect()).collect();
        let en = (0..4).map(|c| (0..n).map(|e| row(c, &p.d[e], dot(&p.d[e], &p.v[(e + 1) % n]))).collect()).collect();
        let f = |a: usize, b: usize| (0..n).map(|i| (0..n).map(|j| minors(&line[a][i], &line[b][j])).collect()).collect();
        let (ab, cd) = (f(0, 1), f(2, 3));
        Sys { n, line, st, en, ab, cd }
    }
}
/// what a candidate solution (det, N) must satisfy strictly to be NOT a square with corners on the sides e
fn outside(p: &Poly, e: &[usize; 4], det: &P, nu: &[P; 4], also_lines: bool) -> Vec<Vec<P>> {
    let c = corners(nu);
    let d2 = mul(det, det);
    let mut a = vec![];
    for i in 0..4 {
        let (v, d) = (&p.v[e[i]], &p.d[e[i]]);
        let x = (sub(&c[i].0, &mul(det, &v.0)), sub(&c[i].1, &mul(det, &v.1)));
        let t = mul(&dot(d, &x), det);
        let l = mul(&dot(d, d), &d2);
        a.push(vec![neg(&t)]);
        a.push(vec![sub(&t, &l)]);
        if also_lines {
            let s = mul(&cross(d, &x), det);
            a.push(vec![s.clone()]);
            a.push(vec![neg(&s)]);
        }
    }
    a
}
fn small(det: &P, nu: &[P; 4], s2: &Z) -> Vec<P> {
    let d2 = mul(det, det);
    let w = add(&mul(&nu[2], &nu[2]), &mul(&nu[3], &nu[3]));
    vec![sub(&mul(&k(s2), &d2), &mul(&k(&z(2)), &w)), d2]
}
/// extreme points of the polytope of a singular quadruple: 4 independent rows among 4 lines and 8 ends
fn vertex_systems(s: &Sys, e: &[usize; 4]) -> Vec<(P, [P; 4])> {
    let mut r: Vec<&Row> = (0..4).map(|c| &s.line[c][e[c]]).collect();
    for c in 0..4 {
        r.push(&s.st[c][e[c]]);
        r.push(&s.en[c][e[c]]);
    }
    let mut out = vec![];
    let mut mm: std::collections::HashMap<(usize, usize), Min> = Default::default();
    for i in 0..12 {
        for j in i + 1..12 {
            mm.insert((i, j), minors(r[i], r[j]));
        }
    }
    for a in 0..12 {
        for b in a + 1..12 {
            for c in b + 1..12 {
                for d in c + 1..12 {
                    let (x, y) = (&mm[&(a, b)], &mm[&(c, d)]);
                    if det4(x, y, [0, 1, 2, 3]).is_empty() {
                        continue;
                    }
                    out.push(cramer(x, y));
                }
            }
        }
    }
    out
}
#[derive(Default, Debug, Clone)]
pub struct FamRep {
    pub regular: usize,
    pub singular: usize,
    pub vertex: usize,
    pub open: Vec<[usize; 4]>,
    pub not_excluded: Vec<[usize; 4]>,
    pub always: Vec<[usize; 4]>,
    pub zero: usize,
}
/// all n^4 assignments (no use of symmetry). open: "infeasible or side^2 < s2" not proved for all m >= m0.
/// not_excluded: "infeasible" alone not proved, though the solution is not identically a point.
pub fn squares_family(p: &Poly, s2: &Z, m0: &Q, threads: usize) -> FamRep {
    let s = Sys::new(p);
    let n = s.n;
    let s = &s;
    let parts: Vec<FamRep> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|th| {
                sc.spawn(move || {
                    let mut r = FamRep::default();
                    for id in (th..n * n).step_by(threads) {
                        let (e0, e1) = (id / n, id % n);
                        for e2 in 0..n {
                            for e3 in 0..n {
                                let e = [e0, e1, e2, e3];
                                let (det, nu) = cramer(&s.ab[e0][e1], &s.cd[e2][e3]);
                                let list = if det.is_empty() {
                                    r.singular += 1;
                                    vertex_systems(s, &e)
                                } else {
                                    r.regular += 1;
                                    vec![(det, nu)]
                                };
                                let sing = s.n > 0 && det4(&s.ab[e0][e1], &s.cd[e2][e3], [0, 1, 2, 3]).is_empty();
                                if sing {
                                    r.vertex += list.len();
                                }
                                let (mut op, mut ne) = (false, false);
                                for (det, nu) in &list {
                                    let mut al = outside(p, &e, det, nu, sing);
                                    let pt = nu[2].is_empty() && nu[3].is_empty();
                                    if pt {
                                        if !sing {
                                            r.zero += 1
                                        } // the point solution: side 0 wherever det != 0; det != 0 needed for a regular system
                                        if !sing && !covered(&[vec![mul(det, det)]], m0, None, 60) {
                                            op = true
                                        }
                                        continue;
                                    }
                                    if !covered(&al, m0, None, 60) {
                                        ne = true;
                                        al.push(small(det, nu, s2));
                                        if !covered(&al, m0, None, 60) {
                                            op = true
                                        }
                                        if !sing {
                                            let c = corners(nu);
                                            let d2 = mul(det, det);
                                            let mut inn = vec![];
                                            for i in 0..4 {
                                                let (v, d) = (&p.v[e[i]], &p.d[e[i]]);
                                                let x = (sub(&c[i].0, &mul(det, &v.0)), sub(&c[i].1, &mul(det, &v.1)));
                                                let t = mul(&dot(d, &x), det);
                                                inn.push(sub(&mul(&dot(d, d), &d2), &t));
                                                inn.push(t);
                                            }
                                            if covered(&[inn], m0, None, 60) {
                                                r.always.push(e)
                                            }
                                        }
                                    }
                                }
                                if op {
                                    r.open.push(e)
                                }
                                if ne {
                                    r.not_excluded.push(e)
                                }
                            }
                        }
                    }
                    r
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut t = FamRep::default();
    for r in parts {
        t.regular += r.regular;
        t.singular += r.singular;
        t.vertex += r.vertex;
        t.zero += r.zero;
        t.open.extend(r.open);
        t.not_excluded.extend(r.not_excluded);
        t.always.extend(r.always);
    }
    t.open.sort();
    t.not_excluded.sort();
    t.always.sort();
    t
}
/// simple polygon for every m >= m0
pub fn simple_family(p: &Poly, m0: &Q) -> Vec<String> {
    let n = p.v.len();
    let mut bad = vec![];
    let one = |c: Vec<Vec<P>>| covered(&c, m0, None, 60);
    for i in 0..n {
        if !one(vec![vec![dot(&p.d[i], &p.d[i])]]) {
            bad.push(format!("side {i} may vanish"))
        }
        let j = (i + 1) % n;
        let c = cross(&p.d[i], &p.d[j]);
        if !one(vec![vec![c.clone()], vec![neg(&c)], vec![dot(&p.d[i], &p.d[j])]]) {
            bad.push(format!("sides {i},{j} may fold back"))
        }
        for l in i + 2..n {
            if (l + 1) % n == i {
                continue;
            }
            let mut a = vec![];
            for (s, t) in [(i, l), (l, i)] {
                let x = cross(&p.d[s], &vsub(&p.v[t], &p.v[s]));
                let y = cross(&p.d[s], &vsub(&p.v[(t + 1) % n], &p.v[s]));
                a.push(vec![x.clone(), y.clone()]);
                a.push(vec![neg(&x), neg(&y)]);
                // both ends of t before the start, or beyond the end, of s in direction d_s
                let (g, h) = (dot(&p.d[s], &vsub(&p.v[t], &p.v[s])), dot(&p.d[s], &vsub(&p.v[(t + 1) % n], &p.v[s])));
                let q = dot(&p.d[s], &p.d[s]);
                a.push(vec![neg(&g), neg(&h)]);
                a.push(vec![sub(&g, &q), sub(&h, &q)]);
            }
            if !one(a) {
                bad.push(format!("sides {i},{l} not separated"))
            }
        }
    }
    bad
}
/// closed disc (c, r) misses the polygon; all vertices strictly within rr of c; for every m >= m0
pub fn annulus_family(p: &Poly, c: &V, r: &P, rr: &P, m0: &Q) -> Vec<String> {
    let n = p.v.len();
    let mut bad = vec![];
    let one = |c: Vec<Vec<P>>| covered(&c, m0, None, 60);
    if !one(vec![vec![r.clone(), rr.clone()]]) {
        bad.push("radius".into())
    }
    let r2 = mul(r, r);
    let q2 = mul(rr, rr);
    for i in 0..n {
        let d = &p.d[i];
        let g = vsub(&p.v[i], c);
        let h = vsub(&p.v[(i + 1) % n], c);
        let l = dot(d, d);
        let x = cross(d, &g);
        // foot parameter -g.d/l ; distance^2 is |g|^2 if g.d >= 0, |h|^2 if h.d <= 0, x^2/l otherwise. line distance > r is always enough
        if !one(vec![
            vec![sub(&mul(&x, &x), &mul(&r2, &l))],
            vec![dot(&g, d), sub(&dot(&g, &g), &r2)],
            vec![neg(&dot(&h, d)), sub(&dot(&h, &h), &r2)],
        ]) {
            bad.push(format!("disc meets side {i}"))
        }
        if !one(vec![vec![sub(&q2, &dot(&g, &g))]]) {
            bad.push(format!("vertex {i} outside"))
        }
    }
    bad
}
pub fn diameter_family(p: &Poly, dd: &P, m0: &Q) -> bool {
    let q = mul(dd, dd);
    (0..p.v.len()).all(|i| {
        (0..i).all(|j| {
            let e = vsub(&p.v[i], &p.v[j]);
            covered(&[vec![sub(&q, &dot(&e, &e))]], m0, None, 60)
        })
    })
}
// ---- one polygon with integer vertices ----
pub type Pt = (Z, Z);
fn c0(v: &[Pt]) -> Poly {
    Poly::new(v.iter().map(|p| (k(&p.0), k(&p.1))).collect())
}
fn val(p: &P) -> Z {
    p.get(0).cloned().unwrap_or_default()
}
pub struct Rep1 {
    pub simple: bool,
    pub winding: i32,
    pub r2: Q,
    pub rr2: Q,
    pub d2: Z,
    pub sq: Vec<(Q, Vec<(Q, Q)>, usize)>,
    pub families: Vec<[usize; 4]>,
    pub singular_hits: usize,
}
pub fn winding(v: &[Pt], c: &Pt) -> i32 {
    let n = v.len();
    let mut w = 0;
    for i in 0..n {
        let (a, b) = (&v[i], &v[(i + 1) % n]);
        let cr = (&b.0 - &a.0) * (&c.1 - &a.1) - (&b.1 - &a.1) * (&c.0 - &a.0);
        if a.1 <= c.1 && b.1 > c.1 && cr.is_positive() {
            w += 1
        }
        if a.1 > c.1 && b.1 <= c.1 && cr.is_negative() {
            w -= 1
        }
    }
    w
}
fn seg_meet(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
    let o = |p: &Pt, q: &Pt, r: &Pt| ((&q.0 - &p.0) * (&r.1 - &p.1) - (&q.1 - &p.1) * (&r.0 - &p.0)).signum();
    let on = |p: &Pt, q: &Pt, r: &Pt| {
        r.0 >= (&p.0).min(&q.0).clone()
            && r.0 <= (&p.0).max(&q.0).clone()
            && r.1 >= (&p.1).min(&q.1).clone()
            && r.1 <= (&p.1).max(&q.1).clone()
    };
    let (e, f, g, h) = (o(a, b, c), o(a, b, d), o(c, d, a), o(c, d, b));
    if e != f && g != h {
        return true;
    }
    (e.is_zero() && on(a, b, c)) || (f.is_zero() && on(a, b, d)) || (g.is_zero() && on(c, d, a)) || (h.is_zero() && on(c, d, b))
}
pub fn simple(v: &[Pt]) -> bool {
    let n = v.len();
    for i in 0..n {
        let (a, b, c) = (&v[i], &v[(i + 1) % n], &v[(i + 2) % n]);
        if a == b {
            return false;
        }
        let (x, y) = ((&b.0 - &a.0, &b.1 - &a.1), (&c.0 - &b.0, &c.1 - &b.1));
        if (&x.0 * &y.1 - &x.1 * &y.0).is_zero() && !(&x.0 * &y.0 + &x.1 * &y.1).is_positive() {
            return false;
        }
        for j in i + 2..n {
            if (j + 1) % n == i {
                continue;
            }
            if seg_meet(a, b, &v[j], &v[(j + 1) % n]) {
                return false;
            }
        }
    }
    true
}
pub fn one(v: &[Pt], c: &Pt) -> Rep1 {
    let n = v.len();
    let p = c0(v);
    let s = Sys::new(&p);
    let q = |x: &Z| Q::from_integer(x.clone());
    let mut r2: Option<Q> = None;
    let mut rr2 = Z::zero();
    let mut d2 = Z::zero();
    for i in 0..n {
        let (a, b) = (&v[i], &v[(i + 1) % n]);
        let g = (&a.0 - &c.0, &a.1 - &c.1);
        let h = (&b.0 - &c.0, &b.1 - &c.1);
        let d = (&b.0 - &a.0, &b.1 - &a.1);
        let gg = &g.0 * &g.0 + &g.1 * &g.1;
        let hh = &h.0 * &h.0 + &h.1 * &h.1;
        let e = if !(&g.0 * &d.0 + &g.1 * &d.1).is_negative() {
            q(&gg)
        } else if !(&h.0 * &d.0 + &h.1 * &d.1).is_positive() {
            q(&hh)
        } else {
            let x = &d.0 * &g.1 - &d.1 * &g.0;
            Q::new(&x * &x, &d.0 * &d.0 + &d.1 * &d.1)
        };
        r2 = Some(match r2 {
            None => e,
            Some(x) => x.min(e),
        });
        rr2 = rr2.max(gg);
        for j in 0..i {
            let e = (&v[i].0 - &v[j].0, &v[i].1 - &v[j].1);
            d2 = d2.max(&e.0 * &e.0 + &e.1 * &e.1);
        }
    }
    let mut found: std::collections::BTreeMap<Vec<(Q, Q)>, (Q, usize)> = Default::default();
    let mut fam = vec![];
    let mut hits = 0;
    let feas = |e: &[usize; 4], det: &P, nu: &[P; 4], l: bool| !outside(&p, e, det, nu, l).iter().any(|a| val(&a[0]).is_positive());
    let mut put = |det: &P, nu: &[P; 4]| {
        let d = val(det);
        let w = (Q::new(val(&nu[2]), d.clone()), Q::new(val(&nu[3]), d.clone()));
        let s2 = (&w.0 * &w.0 + &w.1 * &w.1) * Q::from_integer(z(2));
        let mut c: Vec<(Q, Q)> = corners(nu).iter().map(|x| (Q::new(val(&x.0), d.clone()), Q::new(val(&x.1), d.clone()))).collect();
        c.sort();
        found.entry(c).or_insert((s2, 0)).1 += 1;
    };
    for e0 in 0..n {
        for e1 in 0..n {
            for e2 in 0..n {
                for e3 in 0..n {
                    let e = [e0, e1, e2, e3];
                    let (det, nu) = cramer(&s.ab[e0][e1], &s.cd[e2][e3]);
                    if !det.is_empty() {
                        if (nu[2].is_empty() && nu[3].is_empty()) || !feas(&e, &det, &nu, false) {
                            continue;
                        }
                        put(&det, &nu)
                    } else {
                        let mut pts: Vec<Vec<Q>> = vec![];
                        let mut big = None;
                        for (det, nu) in vertex_systems(&s, &e) {
                            if !feas(&e, &det, &nu, true) {
                                continue;
                            }
                            let d = val(&det);
                            let x: Vec<Q> = nu.iter().map(|a| Q::new(val(a), d.clone())).collect();
                            if !pts.contains(&x) {
                                pts.push(x)
                            }
                            if !(nu[2].is_empty() && nu[3].is_empty()) {
                                big = Some((det, nu))
                            }
                        }
                        if let Some((det, nu)) = big {
                            if pts.len() == 1 {
                                hits += 1;
                                put(&det, &nu)
                            } else {
                                fam.push(e)
                            }
                        }
                    }
                }
            }
        }
    }
    let mut sq: Vec<_> = found.into_iter().map(|(c, (s, n))| (s, c, n)).collect();
    sq.sort_by(|a, b| b.0.cmp(&a.0));
    Rep1 { simple: simple(v), winding: winding(v, c), r2: r2.unwrap(), rr2: q(&rr2), d2, sq, families: fam, singular_hits: hits }
}
/// decimal of x >= 0 rounded up / down
pub fn dec(x: &Q, n: u32, up: bool) -> String {
    let t = Z::from(10).pow(n);
    let y = x * Q::from_integer(t.clone());
    let y = if up { y.ceil() } else { y.floor() }.to_integer();
    let (a, b) = y.div_rem(&t);
    format!("{a}.{:0>w$}", b.to_string(), w = n as usize)
}
/// decimal of sqrt(x) rounded up (n digits)
pub fn sqrt_up(x: &Q, n: u32) -> String {
    let t = Z::from(10).pow(n);
    let y = (x * Q::from_integer(&t * &t)).ceil().to_integer();
    let mut r = y.sqrt();
    if &r * &r < y {
        r += 1
    }
    dec(&Q::new(r, t), n, true)
}
fn q(s: &str) -> Q {
    match s.split_once('/') {
        Some((a, b)) => Q::new(a.parse().unwrap(), b.parse().unwrap()),
        None => Q::from_integer(s.parse().unwrap()),
    }
}
/// a decimal such as -0.0625, exactly
fn decimal(s: &str) -> Q {
    match s.split_once('.') {
        None => q(s),
        Some((a, b)) => Q::new(format!("{a}{b}").parse().unwrap(), z(10).pow(b.len() as u32)),
    }
}
struct Fam {
    v: Vec<[Z; 4]>,
    c: [Z; 4],
    r: [Z; 2],
    rr: [Z; 2],
    d: Option<[Z; 2]>,
    s2: Z,
    m: Q,
}
fn parse(t: &str) -> Fam {
    let mut f = Fam { v: vec![], c: std::array::from_fn(|_| z(0)), r: [z(0), z(0)], rr: [z(0), z(0)], d: None, s2: z(0), m: Q::zero() };
    for l in t.lines() {
        let w: Vec<&str> = l.split_whitespace().collect();
        if w.is_empty() || w[0] == "#" {
            continue;
        }
        let g = |i: usize| -> Z { w[i].parse().unwrap() };
        match w[0] {
            "v" => f.v.push([g(1), g(2), g(3), g(4)]),
            "c" => f.c = [g(1), g(2), g(3), g(4)],
            "r" => f.r = [g(1), g(2)],
            "R" => f.rr = [g(1), g(2)],
            "D" => f.d = Some([g(1), g(2)]),
            "S2" => f.s2 = g(1),
            "M" => f.m = q(w[1]),
            x => panic!("{x}"),
        }
    }
    f
}
fn lin(a: &Z, b: &Z) -> P {
    trim(vec![b.clone(), a.clone()])
}
fn vec4(a: &[Z; 4]) -> V {
    (lin(&a[0], &a[2]), lin(&a[1], &a[3]))
}
fn at4(a: &[Z; 4], m: &Q) -> Pt {
    let g = |x: &Z, y: &Z| x * m.numer() + y * m.denom();
    (g(&a[0], &a[2]), g(&a[1], &a[3]))
} // scaled by the denominator of m
fn run(f: &Fam, th: usize) -> (Vec<String>, FamRep) {
    let p = Poly::new(f.v.iter().map(vec4).collect());
    let mut bad = simple_family(&p, &f.m);
    bad.extend(annulus_family(&p, &vec4(&f.c), &lin(&f.r[0], &f.r[1]), &lin(&f.rr[0], &f.rr[1]), &f.m));
    if let Some(d) = &f.d {
        if !diameter_family(&p, &lin(&d[0], &d[1]), &f.m) {
            bad.push("diameter".into())
        }
    }
    let v: Vec<Pt> = f.v.iter().map(|a| at4(a, &f.m)).collect();
    if winding(&v, &at4(&f.c, &f.m)).abs() != 1 {
        bad.push("centre not inside at m = M".into())
    }
    (bad, squares_family(&p, &f.s2, &f.m, th))
}
fn show(o: &Rep1) {
    println!(
        "  simple {} ; winding number about the centre {} ; R/r <= {} ; D/r <= {}",
        o.simple,
        o.winding,
        sqrt_up(&(&o.rr2 / &o.r2), 7),
        sqrt_up(&(Q::from_integer(o.d2.clone()) / &o.r2), 7)
    );
    println!(
        "  squares {} ; quadruples with a continuum of squares {} ; isolated squares on singular quadruples {}",
        o.sq.len(),
        o.families.len(),
        o.singular_hits
    );
    for s in &o.sq {
        println!("    side/r <= {}  found on {} labelled quadruples", sqrt_up(&(&s.0 / &o.r2), 12), s.2);
    }
}
fn ip(v: &[(i64, i64)]) -> Vec<Pt> {
    v.iter().map(|p| (z(p.0), z(p.1))).collect()
}
// the polygons Q(m) of the paper, equation (1), scaled by 2 so that the centre is integral; sides scale by 2, side^2 by 4
const QM: &str = "v 2 0 0 2\nv 0 0 28 2\nv 0 0 28 28\nv 0 0 2 28\nv 0 2 2 -18\nv -2 2 -6 -18\nv -2 0 -6 2\nv 0 0 -28 2\nv 0 0 -28 -4\nv -2 0 14 -4\nv -2 -2 14 20\nv 0 -2 6 20\nv 0 0 6 -26\nv 0 0 20 -26\nv 0 -2 20 2\nv 2 -2 0 2\nc -1 -1 10 8\nr 1 -13\nR 4 0\nM 1566\n";
fn validate(th: usize) {
    println!("VALIDATION");
    let a = Q::zero();
    let pz = |c: &[i64]| -> P { trim(c.iter().map(|x| z(*x)).collect()) };
    assert!(positive(&pz(&[10, -6, 1]), &a, None) && !positive(&pz(&[9, -6, 1]), &a, None) && !positive(&pz(&[8, -6, 1]), &a, None));
    assert!(
        roots(&pz(&[-6, 11, -6, 1]), &a, None) == 3
            && roots(&pz(&[-6, 11, -6, 1]), &a, Some(&q("5/2"))) == 2
            && roots(&pz(&[9, -6, 1]), &a, None) == 1
    );
    let g = pz(&[624, -500, 100]);
    assert!(
        (0..50).all(|i| sgn(&g, &Q::from_integer(z(i))) > 0) && !positive(&g, &a, None) && !covered(&[vec![g.clone()]], &a, None, 60),
        "negative only on (2.4, 2.6)"
    );
    println!(
        " V1 Sturm: (m-3)^2+1 > 0 proved; (m-3)^2, (m-2)(m-4) refused; (10m-24)(10m-26), positive at every integer, refused; root counts 3, 2, 1"
    );
    let s = |v: &[(i64, i64)], c: (i64, i64)| one(&ip(v), &(z(c.0), z(c.1)));
    let (x, y, w) = (s(&[(0, 0), (6, 0), (2, 5)], (2, 1)), s(&[(0, 0), (4, 0), (0, 3)], (1, 1)), s(&[(0, 0), (10, 0), (-3, 2)], (1, 0)));
    assert!(
        x.sq.len() == 3 && y.sq.len() == 2 && w.sq.len() == 1 && x.families.is_empty() && y.families.is_empty() && w.families.is_empty(),
        "triangles {} {} {}",
        x.sq.len(),
        y.sq.len(),
        w.sq.len()
    );
    println!(" V2 triangles: acute 3, right 2, obtuse 1 squares (classical)");
    let p = s(&[(1, 2), (3, 5), (8, 0), (7, 7), (0, 8)], (5, 5));
    assert!(p.simple && p.sq.len() == 1 && p.families.is_empty() && p.sq[0].0 == Q::new(z(18911250), z(1693 * 1693)), "pentagon");
    println!(" V3 pentagon: one square, side^2 = 18911250/1693^2");
    let u = s(&[(0, 0), (4, 0), (4, 4), (0, 4)], (2, 2));
    assert!(!u.families.is_empty());
    assert!(!simple(&ip(&[(0, 0), (4, 4), (4, 0), (0, 4)])) && !simple(&ip(&[(0, 0), (4, 0), (2, 0), (2, 3)])));
    println!(" V4 negative: unit square reports a continuum; bow-tie and fold-back are not simple");
    let f = parse(&format!("{QM}S2 4097\n"));
    let (b, r) = run(&f, th);
    println!(
        " V5 Q(m), real m >= 1566, side^2 < 4097/4: geometry failures {:?}, open quadruples {}, always a square {}",
        b,
        r.open.len(),
        r.always.len()
    );
    assert!(b.is_empty() && r.open.is_empty(), "V5 {:?}", r.open);
    let f = parse(&format!("{QM}S2 2056\n"));
    let (_, r) = run(&f, th);
    println!(" V6 negative: side^2 < 514 must fail on the square of side sqrt 514 only: open {:?}", r.open);
    assert!(
        !r.open.is_empty()
            && r.open.iter().all(|e| {
                let mut e = *e;
                e.sort();
                e == [0, 3, 7, 11]
            }),
        "V6"
    );
    let f = parse(&format!("{}S2 4097\n", QM.replace("R 4 0", "R 3 0").replace("r 1 -13", "r 1 0")));
    let p = Poly::new(f.v.iter().map(vec4).collect());
    let b = annulus_family(&p, &vec4(&f.c), &lin(&f.r[0], &f.r[1]), &lin(&f.rr[0], &f.rr[1]), &f.m);
    println!(" V7 negative: disc too large and outer circle too small: {} failures", b.len());
    assert!(b.iter().any(|x| x.starts_with("disc")) && b.iter().any(|x| x.starts_with("vertex")));
    let (_, r) = run(&parse("v 1 2 0 0\nv 3 5 0 0\nv 8 0 0 0\nv 7 7 0 0\nv 0 8 0 0\nc 5 5 0 0\nr 1 0\nR 9 0\nS2 1000000\nM 100\n"), th);
    println!(" V8 negative: the pentagon scaled by m must fail: open {}", r.open.len());
    assert!(r.open.len() == 4 && r.always.len() == 4);
    println!("VALIDATION PASS");
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let th = 12;
    validate(th);
    let t = std::fs::read_to_string(&a[2]).unwrap();
    match a[1].as_str() {
        "fam" => {
            let f = parse(&t);
            let (b, r) = run(&f, th);
            let lim = Q::new(f.rr[0].clone(), f.r[0].clone());
            println!(
                "family of {}-gons, all REAL m >= {}: annulus ratio (R m + R')/(r m + r') -> {} = {} (down) {} (up)",
                f.v.len(),
                f.m,
                lim,
                dec(&lim, 8, false),
                dec(&lim, 8, true)
            );
            println!("side^2 bound {}", f.s2);
            println!("geometry (simple, disc, outer circle, diameter, centre inside): failures {:?}", b);
            println!(
                "quadruples: regular {} , singular {} with {} vertex systems, point solutions {}",
                r.regular, r.singular, r.vertex, r.zero
            );
            println!("quadruples where 'no square, or side^2 < bound' is not proved: {:?}", r.open);
            println!("quadruples where 'no square' alone is not proved: {:?}", r.not_excluded);
            println!("quadruples with a square, strictly inside the sides, for all m: {:?}", r.always);
            if b.is_empty() && r.open.is_empty() {
                println!("CERTIFIED")
            } else {
                println!("NOT CERTIFIED");
                std::process::exit(1)
            }
        }
        "at" => {
            let f = parse(&t);
            for m in &a[3..] {
                let m = q(m);
                let v: Vec<Pt> = f.v.iter().map(|a| at4(a, &m)).collect();
                let o = one(&v, &at4(&f.c, &m));
                println!("m = {m}");
                show(&o);
                if let Some(s) = o.sq.first() {
                    println!("    largest side (unscaled) <= {}", sqrt_up(&(&s.0 / Q::from_integer(m.denom() * m.denom())), 6))
                }
            }
        }
        "poly" => {
            // the decimals are read exactly as rational numbers, then scaled by a common denominator
            let c: Vec<(Q, Q)> = t
                .lines()
                .filter(|l| !l.starts_with('#'))
                .map(|l| l.split_whitespace().map(decimal).collect::<Vec<_>>())
                .filter(|x| x.len() == 2)
                .map(|x| (x[0].clone(), x[1].clone()))
                .collect();
            let (c0, c) = (c[0].clone(), &c[1..]); // the first line is the centre
            let mut s = z(1);
            for p in c.iter().chain([&c0]) {
                s = s.lcm(p.0.denom()).lcm(p.1.denom());
            }
            let sc =
                |p: &(Q, Q)| -> Pt { ((&p.0 * Q::from_integer(s.clone())).to_integer(), (&p.1 * Q::from_integer(s.clone())).to_integer()) };
            println!("{}: n = {}", a[2], c.len());
            show(&one(&c.iter().map(sc).collect::<Vec<_>>(), &sc(&c0)))
        }
        _ => panic!(),
    }
}
