//! Exact rational geometry of a polygon: its inscribed squares and its inradius.
//!
//! No floating-point number decides anything here.  Floats appear in two places only, and
//! both are guesses that are then checked exactly: where to look for a deep point, and in
//! which order to visit the squares of a covering.
//!
//! `v` is a simple polygon, `d(x)` the distance from `x` to its boundary, `rho = max d` the inradius.
//!
//! * "`x` is a deep point": a rational witness `x` with `d(x)^2` computed exactly.
//! * "no point is deeper than `(1 + eps) r`": a covering by squares whose centre
//!   `c` satisfies `d(c) + half diagonal <= (1 + eps) r`; `d` is 1-Lipschitz.  Square roots are
//!   replaced by rational upper and lower bounds.
//! * `rho` is enclosed in `[lo, lo (1 + eps)]` by branch and bound.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeSet, BinaryHeap};

/// An exact rational number.
pub type Q = BigRational;
/// An exact point.
pub type Pt = (Q, Q);

fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

/// Parses `12`, `-3.25`, `7/3`.
pub fn parse_q(s: &str) -> Result<Q, String> {
    let s = s.trim();
    if let Some((a, b)) = s.split_once('/') {
        let (a, b) = (parse_q(a)?, parse_q(b)?);
        if b.is_zero() {
            return Err(format!("zero denominator in {s}"));
        }
        return Ok(a / b);
    }
    let (neg, body) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let (int, frac) = body.split_once('.').unwrap_or((body, ""));
    if int.is_empty() && frac.is_empty() || !int.chars().chain(frac.chars()).all(|c| c.is_ascii_digit()) {
        return Err(format!("not a number: {s}"));
    }
    let digits: BigInt = format!("{int}{frac}").parse().map_err(|_| format!("not a number: {s}"))?;
    let den = num_traits::pow(BigInt::from(10), frac.len());
    let v = Q::new(digits, den);
    Ok(if neg { -v } else { v })
}

/// Parses `x,y;x,y;...` (an optional leading `POLY` is ignored).
pub fn parse_poly(text: &str) -> Result<Vec<Pt>, String> {
    let text = text.trim();
    let text = text.strip_prefix("POLY").unwrap_or(text);
    let mut out = Vec::new();
    for pair in text.split(';').filter(|p| !p.trim().is_empty()) {
        let (x, y) = pair.split_once(',').ok_or_else(|| format!("expected x,y in {pair}"))?;
        out.push((parse_q(x)?, parse_q(y)?));
    }
    if out.len() < 3 {
        return Err("a polygon needs at least three vertices".into());
    }
    Ok(out)
}

/// Decimal rendering of a rational, for printing only.
pub fn f(x: &Q) -> f64 {
    x.to_f64().unwrap_or(f64::NAN)
}

fn sub(a: &Pt, b: &Pt) -> Pt {
    (&a.0 - &b.0, &a.1 - &b.1)
}
fn cross(a: &Pt, b: &Pt) -> Q {
    &a.0 * &b.1 - &a.1 * &b.0
}
fn dot(a: &Pt, b: &Pt) -> Q {
    &a.0 * &b.0 + &a.1 * &b.1
}

/// Rational lower bound for `sqrt(x)`, relative error below `10^-14`.
pub fn sqrt_down(x: &Q) -> Q {
    if !x.is_positive() {
        return Q::zero();
    }
    let s = num_traits::pow(BigInt::from(10), 14);
    let n = x.numer() * x.denom() * &s * &s;
    Q::new(n.sqrt(), x.denom() * &s)
}

/// Rational upper bound for `sqrt(x)`.
pub fn sqrt_up(x: &Q) -> Q {
    if !x.is_positive() {
        return Q::zero();
    }
    let s = num_traits::pow(BigInt::from(10), 14);
    let n = x.numer() * x.denom() * &s * &s;
    Q::new(n.sqrt() + BigInt::one(), x.denom() * &s)
}

/// A rational number above `sqrt(2)`.
fn sqrt2_up() -> Q {
    Q::new(BigInt::from(14_142_136), BigInt::from(10_000_000))
}

/// Exact squared distance from `p` to the segment `ab`.
pub fn seg_d2(p: &Pt, a: &Pt, b: &Pt) -> Q {
    let d = sub(b, a);
    let mut t = dot(&sub(p, a), &d) / dot(&d, &d);
    if t.is_negative() {
        t = Q::zero();
    } else if t > Q::one() {
        t = Q::one();
    }
    let e = (&a.0 + &t * &d.0 - &p.0, &a.1 + &t * &d.1 - &p.1);
    dot(&e, &e)
}

/// Exact squared distance from `p` to the boundary of `v`.
pub fn bd2(v: &[Pt], p: &Pt) -> Q {
    let n = v.len();
    (0..n).map(|i| seg_d2(p, &v[i], &v[(i + 1) % n])).min().unwrap_or_else(Q::zero)
}

/// Exact: `p` is strictly inside `v` (false on the boundary).
pub fn inside(v: &[Pt], p: &Pt) -> bool {
    let n = v.len();
    let mut odd = false;
    for i in 0..n {
        let (a, b) = (&v[i], &v[(i + 1) % n]);
        if (a.1 > p.1) != (b.1 > p.1) {
            let x = &a.0 + (&p.1 - &a.1) * (&b.0 - &a.0) / (&b.1 - &a.1);
            if p.0 < x {
                odd = !odd;
            }
        }
    }
    odd && bd2(v, p).is_positive()
}

/// Twice the signed area.
pub fn area2(v: &[Pt]) -> Q {
    let n = v.len();
    (0..n).fold(Q::zero(), |s, i| s + cross(&v[i], &v[(i + 1) % n]))
}

/// Proper crossing or touching of the closed segments `ab`, `cd`.
pub fn segments_cross(a: &Pt, b: &Pt, c: &Pt, d: &Pt) -> bool {
    let d1 = cross(&sub(d, c), &sub(a, c));
    let d2 = cross(&sub(d, c), &sub(b, c));
    let d3 = cross(&sub(b, a), &sub(c, a));
    let d4 = cross(&sub(b, a), &sub(d, a));
    if !d1.is_zero() && !d2.is_zero() && !d3.is_zero() && !d4.is_zero() && d1.is_positive() != d2.is_positive() && d3.is_positive() != d4.is_positive() {
        return true;
    }
    let on = |p: &Pt, s: &Pt, t: &Pt, dd: &Q| {
        dd.is_zero()
            && (&s.0).min(&t.0) <= &p.0
            && &p.0 <= (&s.0).max(&t.0)
            && (&s.1).min(&t.1) <= &p.1
            && &p.1 <= (&s.1).max(&t.1)
    };
    on(a, c, d, &d1) || on(b, c, d, &d2) || on(c, a, b, &d3) || on(d, a, b, &d4)
}

/// Exact: the polygon neither touches nor crosses itself.
pub fn is_simple(v: &[Pt]) -> bool {
    let n = v.len();
    for i in 0..n {
        for j in i + 1..n {
            if (j + 1) % n == i || (i + 1) % n == j {
                continue;
            }
            if segments_cross(&v[i], &v[(i + 1) % n], &v[j], &v[(j + 1) % n]) {
                return false;
            }
        }
    }
    true
}

// ------------------------------------------------------------------ inscribed squares

/// One inscribed square.
#[derive(Clone, Debug)]
pub struct Square {
    /// Side squared (rational).
    pub side2: Q,
    /// The four corners, counter-clockwise.
    pub corners: [Pt; 4],
    /// The edge each corner lies on.
    pub edges: [usize; 4],
}

/// Result of the square enumeration.
#[derive(Clone, Debug, Default)]
pub struct Squares {
    /// All inscribed squares, largest first.
    pub squares: Vec<Square>,
    /// Edge quadruples whose equations leave a continuous family of genuine squares.
    /// Must be empty for the list to be complete.
    pub families: Vec<[usize; 4]>,
}

fn rank(rows: &[Vec<Q>]) -> usize {
    let mut m: Vec<Vec<Q>> = rows.to_vec();
    let cols = m.first().map_or(0, Vec::len);
    let mut rk = 0;
    for col in 0..cols {
        let Some(piv) = (rk..m.len()).find(|&r| !m[r][col].is_zero()) else { continue };
        m.swap(rk, piv);
        for r in 0..m.len() {
            if r != rk && !m[r][col].is_zero() {
                let fac = &m[r][col] / &m[rk][col];
                let pivot_row = m[rk].clone();
                for (x, y) in m[r].iter_mut().zip(&pivot_row) {
                    *x = &*x - &fac * y;
                }
            }
        }
        rk += 1;
    }
    rk
}

/// Every inscribed square of the polygon, exactly.
///
/// A square with corners `p, p + v, p + v + Rv, p + Rv` (`R` the quarter turn) has each corner
/// on some edge.  For a fixed choice of four edges, "corner j is on the line of edge e_j" is
/// one linear equation in `(p, v)`; the 4 x 4 system is solved by Cramer's rule over the
/// integers (the vertices are first scaled to integers), and the solution is kept if every
/// corner lies on its closed edge and `v != 0`.  Singular systems are classified with exact
/// ranks: no solution, only point-sized squares, or a genuine family (reported).
pub fn inscribed_squares(v: &[Pt]) -> Squares {
    let n = v.len();
    // scale to integers
    let mut den = BigInt::one();
    for p in v {
        den = num_integer::lcm(den, p.0.denom().clone());
        den = num_integer::lcm(den, p.1.denom().clone());
    }
    let iv: Vec<(BigInt, BigInt)> = v.iter().map(|p| ((&p.0 * Q::from_integer(den.clone())).to_integer(), (&p.1 * Q::from_integer(den.clone())).to_integer())).collect();
    // line of edge i: N . X = c
    let lines: Vec<(BigInt, BigInt, BigInt)> = (0..n)
        .map(|i| {
            let (a, b) = (&iv[i], &iv[(i + 1) % n]);
            let (nx, ny) = (&b.1 - &a.1, &a.0 - &b.0);
            let c = &nx * &a.0 + &ny * &a.1;
            (nx, ny, c)
        })
        .collect();
    let lohi: Vec<[BigInt; 4]> = (0..n)
        .map(|i| {
            let (a, b) = (&iv[i], &iv[(i + 1) % n]);
            [(&a.0).min(&b.0).clone(), (&a.0).max(&b.0).clone(), (&a.1).min(&b.1).clone(), (&a.1).max(&b.1).clone()]
        })
        .collect();
    // The first edge index e0 is the smallest of the four; the values of e0 are independent
    // of each other and are shared out among threads.  The result does not depend on the
    // number of threads: the squares are merged into one ordered set.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(1, |x| x.get()).min(n.max(1));
    let parts: Vec<(Vec<Square>, Vec<[usize; 4]>)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|_| {
                sc.spawn(|| {
                    let (mut sq, mut fam) = (Vec::new(), Vec::new());
                    loop {
                        let e0 = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if e0 >= n {
                            break;
                        }
                        squares_with_first_edge(e0, n, &lines, &lohi, &den, &mut sq, &mut fam);
                    }
                    (sq, fam)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap_or_default()).collect()
    });
    let mut seen: BTreeSet<Vec<Pt>> = BTreeSet::new();
    let mut out = Squares::default();
    let mut all: Vec<Square> = parts.iter().flat_map(|p| p.0.iter().cloned()).collect();
    all.sort_by(|x, y| y.side2.cmp(&x.side2).then_with(|| x.edges.cmp(&y.edges)));
    for s in all {
        let mut key = s.corners.to_vec();
        key.sort();
        if seen.insert(key) {
            out.squares.push(s);
        }
    }
    out.families = parts.into_iter().flat_map(|p| p.1).collect();
    out.families.sort();
    out
}

/// The squares whose first corner lies on edge `e0` and whose other corners lie on edges with
/// index at least `e0` (every inscribed square has such a labelling).
fn squares_with_first_edge(e0: usize, n: usize, lines: &[(BigInt, BigInt, BigInt)], lohi: &[[BigInt; 4]], den: &BigInt, out: &mut Vec<Square>, families: &mut Vec<[usize; 4]>) {
    let row = |e: usize, j: usize| -> [BigInt; 5] {
        let (nx, ny, c) = &lines[e];
        let (z3, z4) = match j {
            0 => (BigInt::zero(), BigInt::zero()),
            1 => (nx.clone(), ny.clone()),
            2 => (nx + ny, ny - nx),
            _ => (ny.clone(), -nx),
        };
        [nx.clone(), ny.clone(), z3, z4, c.clone()]
    };
    // 2 x 2 minors of two rows, for every pair of the five columns
    const PAIRS: [(usize, usize); 10] = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)];
    let minors = |r0: &[BigInt; 5], r1: &[BigInt; 5]| -> Vec<BigInt> { PAIRS.iter().map(|&(a, b)| &r0[a] * &r1[b] - &r0[b] * &r1[a]).collect() };
    let pair_index = |a: usize, b: usize| PAIRS.iter().position(|&p| p == (a, b)).unwrap_or(0);
    // determinant of the 4 x 4 matrix made of the columns `cols` (ascending), by Laplace
    // expansion along the first two rows
    let det4 = |top: &[BigInt], bot: &[BigInt], cols: [usize; 4]| -> BigInt {
        let mut s = BigInt::zero();
        for i in 0..4 {
            for j in i + 1..4 {
                let rest: Vec<usize> = (0..4).filter(|&k| k != i && k != j).collect();
                let term = &top[pair_index(cols[i], cols[j])] * &bot[pair_index(cols[rest[0]], cols[rest[1]])];
                if (i + j) % 2 == 1 {
                    s += term;
                } else {
                    s -= term;
                }
            }
        }
        s
    };
    let rows3: Vec<[BigInt; 5]> = (0..n).map(|e| row(e, 3)).collect();
    let r0 = row(e0, 0);
    for e1 in e0..n {
        let r1 = row(e1, 1);
        let top = minors(&r0, &r1);
        for e2 in e0..n {
            let r2 = row(e2, 2);
            for e3 in e0..n {
                let r3 = &rows3[e3];
                let bot = minors(&r2, r3);
                let es = [e0, e1, e2, e3];
                let d = det4(&top, &bot, [0, 1, 2, 3]);
                if d.is_zero() {
                    // singular: none, point-sized family, or a genuine family
                    let rows: Vec<Vec<Q>> = [&r0, &r1, &r2, r3].iter().map(|r| r.iter().map(|x| Q::from_integer(x.clone())).collect()).collect();
                    let coef: Vec<Vec<Q>> = rows.iter().map(|r| r[..4].to_vec()).collect();
                    if rank(&coef) != rank(&rows) {
                        continue; // inconsistent
                    }
                    let mut forced = rows.clone();
                    forced.push(vec![q(0), q(0), q(1), q(0), q(0)]);
                    forced.push(vec![q(0), q(0), q(0), q(1), q(0)]);
                    if rank(&forced) != rank(&rows) {
                        families.push(es);
                    }
                    continue;
                }
                // Cramer: x_k = det(columns with k replaced by the right side) / d.
                // Moving column 4 into position k costs (3 - k) transpositions.
                let num = |k: usize| -> BigInt {
                    let mut cols: Vec<usize> = (0..4).filter(|&c| c != k).collect();
                    cols.push(4);
                    let val = det4(&top, &bot, [cols[0], cols[1], cols[2], cols[3]]);
                    if (3 - k) % 2 == 1 { -val } else { val }
                };
                // corner 0 first: most candidates fail here, and it needs only two numerators
                let (mut px, mut py, mut dd) = (num(0), num(1), d);
                let neg = dd.is_negative();
                if neg {
                    px = -px;
                    py = -py;
                    dd = -dd;
                }
                let l = &lohi[e0];
                if !(&l[0] * &dd <= px && px <= &l[1] * &dd && &l[2] * &dd <= py && py <= &l[3] * &dd) {
                    continue;
                }
                let (mut a, mut b) = (num(2), num(3));
                if neg {
                    a = -a;
                    b = -b;
                }
                if a.is_zero() && b.is_zero() {
                    continue;
                }
                let cs = [(px.clone(), py.clone()), (&px + &a, &py + &b), (&px + &a - &b, &py + &b + &a), (&px - &b, &py + &a)];
                let ok = es.iter().zip(&cs).all(|(&e, c)| {
                    let l = &lohi[e];
                    &l[0] * &dd <= c.0 && c.0 <= &l[1] * &dd && &l[2] * &dd <= c.1 && c.1 <= &l[3] * &dd
                });
                if !ok {
                    continue;
                }
                let scale = &dd * den;
                let corners: Vec<Pt> = cs.iter().map(|c| (Q::new(c.0.clone(), scale.clone()), Q::new(c.1.clone(), scale.clone()))).collect();
                let side2 = Q::new(&a * &a + &b * &b, &scale * &scale);
                out.push(Square { side2, corners: [corners[0].clone(), corners[1].clone(), corners[2].clone(), corners[3].clone()], edges: es });
            }
        }
    }
}

// ------------------------------------------------------------------ floating-point guesses

fn fl(v: &[Pt]) -> Vec<(f64, f64)> {
    v.iter().map(|p| (f(&p.0), f(&p.1))).collect()
}

fn f_bd(v: &[(f64, f64)], p: (f64, f64)) -> f64 {
    let n = v.len();
    let mut best = f64::INFINITY;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (v[i], v[(i + 1) % n]);
        let (dx, dy) = (bx - ax, by - ay);
        let t = (((p.0 - ax) * dx + (p.1 - ay) * dy) / (dx * dx + dy * dy)).clamp(0.0, 1.0);
        best = best.min((ax + t * dx - p.0).hypot(ay + t * dy - p.1));
    }
    best
}

fn f_inside(v: &[(f64, f64)], p: (f64, f64)) -> bool {
    let n = v.len();
    let mut odd = false;
    for i in 0..n {
        let ((ax, ay), (bx, by)) = (v[i], v[(i + 1) % n]);
        if (ay > p.1) != (by > p.1) && p.0 < ax + (p.1 - ay) * (bx - ax) / (by - ay) {
            odd = !odd;
        }
    }
    odd
}

/// A guess (floats only) for the deepest point of the piece `a`, depth measured in `v`.
fn guess_deepest(v: &[(f64, f64)], a: &[(f64, f64)], grid: usize) -> Option<(f64, f64)> {
    let (mut x0, mut y0, mut x1, mut y1) = (f64::INFINITY, f64::INFINITY, f64::NEG_INFINITY, f64::NEG_INFINITY);
    for p in a {
        x0 = x0.min(p.0);
        y0 = y0.min(p.1);
        x1 = x1.max(p.0);
        y1 = y1.max(p.1);
    }
    let (w, h) = (x1 - x0, y1 - y0);
    let (mut best, mut at) = (-1.0, None);
    for i in 0..grid {
        for j in 0..grid {
            let p = (x0 + (i as f64 + 0.5) * w / grid as f64, y0 + (j as f64 + 0.5) * h / grid as f64);
            if f_inside(a, p) {
                let d = f_bd(v, p);
                if d > best {
                    best = d;
                    at = Some(p);
                }
            }
        }
    }
    let mut at = at?;
    let mut step = w.max(h) / grid as f64;
    while step > 1e-10 * w.max(h) {
        let mut moved = false;
        for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (1.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (-1.0, -1.0)] {
            let p = (at.0 + dx * step, at.1 + dy * step);
            if f_inside(a, p) {
                let d = f_bd(v, p);
                if d > best {
                    best = d;
                    at = p;
                    moved = true;
                }
            }
        }
        if !moved {
            step /= 2.0;
        }
    }
    Some(at)
}

fn round_to(x: f64, digits: u32) -> Q {
    let s = 10f64.powi(digits as i32);
    Q::new(BigInt::from((x * s).round() as i128), num_traits::pow(BigInt::from(10), digits as usize))
}

// ------------------------------------------------------------------ the two proofs

/// A rational point strictly inside the piece `a` with `d(x)^2 > r2` (depth measured in `v`).
/// Found with floats, CHECKED exactly.
pub fn witness(v: &[Pt], a: &[Pt], r2: &Q, vf: &[(f64, f64)]) -> Option<Pt> {
    witness_depth(v, a, r2, vf).map(|x| x.0)
}

/// As [`witness`], also returning the exact squared depth of the point found.
pub fn witness_depth(v: &[Pt], a: &[Pt], r2: &Q, vf: &[(f64, f64)]) -> Option<(Pt, Q)> {
    let g = guess_deepest(vf, &fl(a), 36)?;
    let big = vf.iter().fold(1.0f64, |m, p| m.max(p.0.abs()).max(p.1.abs()));
    for digits in [6u32, 9, 12] {
        if big * 10f64.powi(digits as i32) > 1e30 {
            break;
        }
        let p = (round_to(g.0, digits), round_to(g.1, digits));
        if inside(a, &p) {
            let d2 = bd2(v, &p);
            if &d2 > r2 {
                return Some((p, d2));
            }
        }
    }
    None
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Key(u64, usize);

fn key(x: f64) -> u64 {
    x.max(0.0).to_bits()
}

/// `Some(true)` if it is PROVED that every point of the piece `a` has
/// `d <= (1 + eps) sqrt(r2)`; `None` if the covering did not finish (nothing is claimed).
pub fn covered(v: &[Pt], a: &[Pt], r2: &Q, eps: &Q, max_cells: usize) -> Option<bool> {
    let r_lo = sqrt_down(r2);
    let bar = &r_lo * (Q::one() + eps);
    let hmin = &r_lo * eps / q(64);
    let vf = fl(v);
    let (cx, cy, h) = bbox_cell(a);
    let mut cells: Vec<(Q, Q, Q)> = vec![(cx, cy, h)];
    let mut heap = BinaryHeap::new();
    heap.push(Key(0, 0));
    let mut count = 0;
    let s2 = sqrt2_up();
    while let Some(Key(_, idx)) = heap.pop() {
        count += 1;
        if count > max_cells {
            return None;
        }
        let (cx, cy, h) = cells[idx].clone();
        let c = (cx.clone(), cy.clone());
        let diag = &h * &s2;
        if !inside(a, &c) && bd2(a, &c) > &diag * &diag {
            continue; // the square does not meet the piece
        }
        if sqrt_up(&bd2(v, &c)) + &diag <= bar {
            continue; // proved on this square
        }
        if h < hmin {
            return None; // too close to call
        }
        let half = &h / q(2);
        for sx in [-1, 1] {
            for sy in [-1, 1] {
                let nc = (&cx + q(sx) * &half, &cy + q(sy) * &half);
                let g = f_bd(&vf, (f(&nc.0), f(&nc.1)));
                cells.push((nc.0, nc.1, half.clone()));
                heap.push(Key(key(g), cells.len() - 1));
            }
        }
    }
    Some(true)
}

fn bbox_cell(a: &[Pt]) -> (Q, Q, Q) {
    let x0 = a.iter().map(|p| &p.0).min().cloned().unwrap_or_else(Q::zero);
    let x1 = a.iter().map(|p| &p.0).max().cloned().unwrap_or_else(Q::zero);
    let y0 = a.iter().map(|p| &p.1).min().cloned().unwrap_or_else(Q::zero);
    let y1 = a.iter().map(|p| &p.1).max().cloned().unwrap_or_else(Q::zero);
    let h = (&x1 - &x0).max(&y1 - &y0) / q(2);
    ((&x0 + &x1) / q(2), (&y0 + &y1) / q(2), h)
}

/// `lo2` with a point of depth `sqrt(lo2)` strictly inside `v`, and a PROOF (covering) that no
/// point of `v` is deeper than `(1 + eps) sqrt(lo2)`.  Branch and bound: the best exact
/// witness found so far is the bar each remaining square is tested against.
///
/// Since 2026-12-06 this runs [`enclose_core`]: the same branch and bound, visiting the same
/// squares in the same order and taking every decision the exact reference
/// ([`enclose_rho_witness_ref`]) takes, but each decision is first tried with certified f64
/// interval arithmetic and computed exactly only when the intervals cannot decide it.  The
/// result is identical (same `lo2`, same witness); `rhobench` checks this against the reference.
pub fn enclose_rho(v: &[Pt], eps: &Q, max_cells: usize) -> Result<Q, String> {
    enclose_core(v, eps, max_cells).map(|x| x.0)
}

/// As [`enclose_rho`], also returning the witness: a rational point strictly inside `v` whose
/// exact squared depth is `lo2`.  Same result as [`enclose_rho_witness_ref`], faster.
pub fn enclose_rho_witness(v: &[Pt], eps: &Q, max_cells: usize) -> Result<(Q, Pt), String> {
    let (best2, bestp) = enclose_core(v, eps, max_cells)?;
    bestp.map(|p| (best2, p)).ok_or_else(|| "no interior witness".to_string())
}

/// The exact reference (the algorithm as written before 2026-12-06, every decision in rational
/// arithmetic).  Kept for validation: [`enclose_rho_witness`] must return the same result.
pub fn enclose_rho_witness_ref(v: &[Pt], eps: &Q, max_cells: usize) -> Result<(Q, Pt), String> {
    let vf = fl(v);
    let mut best2 = Q::zero();
    let mut bestp: Option<Pt> = None;
    if let Some(g) = guess_deepest(&vf, &vf, 60) {
        let p = (round_to(g.0, 9), round_to(g.1, 9));
        if inside(v, &p) {
            best2 = bd2(v, &p);
            bestp = Some(p);
        }
    }
    let (cx, cy, h) = bbox_cell(v);
    let mut cells: Vec<(Q, Q, Q)> = vec![(cx, cy, h)];
    let mut heap = BinaryHeap::new();
    heap.push(Key(0, 0));
    let mut count = 0;
    let s2 = sqrt2_up();
    let one_eps = Q::one() + eps;
    while let Some(Key(_, idx)) = heap.pop() {
        count += 1;
        if count > max_cells {
            return Err("could not enclose the inradius; raise eps".into());
        }
        let (cx, cy, h) = cells[idx].clone();
        let c = (cx.clone(), cy.clone());
        let diag = &h * &s2;
        let g2 = bd2(v, &c);
        let isin = inside(v, &c);
        if !isin && g2 > &diag * &diag {
            continue;
        }
        if isin && g2 > best2 {
            best2 = g2.clone();
            bestp = Some(c.clone());
        }
        if sqrt_up(&g2) + &diag <= sqrt_down(&best2) * &one_eps {
            continue;
        }
        let half = &h / q(2);
        for sx in [-1, 1] {
            for sy in [-1, 1] {
                let nc = (&cx + q(sx) * &half, &cy + q(sy) * &half);
                let g = f_bd(&vf, (f(&nc.0), f(&nc.1)));
                cells.push((nc.0, nc.1, half.clone()));
                heap.push(Key(key(g), cells.len() - 1));
            }
        }
    }
    bestp.map(|p| (best2, p)).ok_or_else(|| "no interior witness".to_string())
}

// ---- certified f64 intervals for enclose_core (outward rounding by next_down / next_up; any
// non-finite value makes the interval useless and the exact computation decides)

#[derive(Clone, Copy, Debug)]
struct Iv64 {
    lo: f64,
    hi: f64,
}

impl Iv64 {
    fn pt(x: f64) -> Iv64 {
        Iv64 { lo: x, hi: x }
    }
    fn ok(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }
    fn add(self, o: Iv64) -> Iv64 {
        Iv64 { lo: (self.lo + o.lo).next_down(), hi: (self.hi + o.hi).next_up() }
    }
    fn sub(self, o: Iv64) -> Iv64 {
        Iv64 { lo: (self.lo - o.hi).next_down(), hi: (self.hi - o.lo).next_up() }
    }
    fn mul(self, o: Iv64) -> Iv64 {
        let c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        let lo = c.iter().cloned().fold(f64::INFINITY, f64::min);
        let hi = c.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        if c.iter().any(|x| x.is_nan()) {
            return Iv64 { lo: f64::NAN, hi: f64::NAN };
        }
        Iv64 { lo: lo.next_down(), hi: hi.next_up() }
    }
    /// Square (>= 0).
    fn sqr(self) -> Iv64 {
        let (a, b) = (self.lo.abs(), self.hi.abs());
        let m = a.max(b);
        let lo = if self.lo <= 0.0 && self.hi >= 0.0 { 0.0 } else { (a.min(b) * a.min(b)).next_down().max(0.0) };
        Iv64 { lo, hi: (m * m).next_up() }
    }
    /// Quotient; the divisor must have lo > 0.
    fn div_pos(self, d: Iv64) -> Iv64 {
        if !(d.lo > 0.0) {
            return Iv64 { lo: f64::NAN, hi: f64::NAN };
        }
        let c = [self.lo / d.lo, self.lo / d.hi, self.hi / d.lo, self.hi / d.hi];
        let lo = c.iter().cloned().fold(f64::INFINITY, f64::min);
        let hi = c.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        Iv64 { lo: lo.next_down(), hi: hi.next_up() }
    }
    fn clamp01(self) -> Iv64 {
        Iv64 { lo: self.lo.clamp(0.0, 1.0), hi: self.hi.clamp(0.0, 1.0) }
    }
}

/// Exact enclosure of a rational: `lo <= x <= hi`, checked in rational arithmetic.
fn iv_q(x: &Q) -> Option<Iv64> {
    let m = f(x);
    if !m.is_finite() {
        return None;
    }
    let mut lo = m;
    while Q::from_float(lo).map_or(true, |r| &r > x) {
        lo = lo.next_down();
        if !lo.is_finite() {
            return None;
        }
    }
    let mut hi = m;
    while Q::from_float(hi).map_or(true, |r| &r < x) {
        hi = hi.next_up();
        if !hi.is_finite() {
            return None;
        }
    }
    Some(Iv64 { lo, hi })
}

/// Enclosure of the squared distance from `p` to the boundary (same formula as [`seg_d2`]:
/// clamped projection parameter; the clamp is monotone, so the enclosure is valid).
fn iv_bd2(vi: &[(Iv64, Iv64)], di: &[(Iv64, Iv64, Iv64)], p: (Iv64, Iv64)) -> Iv64 {
    let mut lo = f64::INFINITY;
    let mut hi = f64::INFINITY;
    for i in 0..vi.len() {
        let (ax, ay) = vi[i];
        let (dx, dy, dd) = di[i];
        let (px, py) = (p.0.sub(ax), p.1.sub(ay));
        let t = px.mul(dx).add(py.mul(dy)).div_pos(dd);
        if !t.ok() {
            return Iv64 { lo: f64::NAN, hi: f64::NAN };
        }
        let t = t.clamp01();
        let ex = ax.add(t.mul(dx)).sub(p.0);
        let ey = ay.add(t.mul(dy)).sub(p.1);
        let e2 = ex.sqr().add(ey.sqr());
        lo = lo.min(e2.lo);
        hi = hi.min(e2.hi);
    }
    Iv64 { lo: lo.max(0.0), hi }
}

/// Interval version of [`inside`] (without its final `bd2 > 0` test): `Some(odd)` when every
/// crossing decision is certain, `None` otherwise.
fn iv_odd(vi: &[(Iv64, Iv64)], p: (Iv64, Iv64)) -> Option<bool> {
    let n = vi.len();
    let mut odd = false;
    for i in 0..n {
        let (a, b) = (vi[i], vi[(i + 1) % n]);
        let gt = |y: Iv64| -> Option<bool> {
            if y.lo > p.1.hi {
                Some(true)
            } else if y.hi <= p.1.lo {
                Some(false)
            } else {
                None
            }
        };
        if gt(a.1)? != gt(b.1)? {
            let dy = b.1.sub(a.1);
            let num = p.1.sub(a.1).mul(b.0.sub(a.0));
            let q = if dy.lo > 0.0 {
                num.div_pos(dy)
            } else if dy.hi < 0.0 {
                Iv64 { lo: 0.0, hi: 0.0 }.sub(num).div_pos(Iv64 { lo: -dy.hi, hi: -dy.lo })
            } else {
                return None;
            };
            let x = a.0.add(q);
            if !x.ok() {
                return None;
            }
            if p.0.hi < x.lo {
                odd = !odd;
            } else if p.0.lo >= x.hi {
            } else {
                return None;
            }
        }
    }
    Some(odd)
}

/// The branch and bound of [`enclose_rho_witness_ref`], with the same squares, the same visiting
/// order (the same float keys) and the same decisions; each decision is first tried with the
/// certified intervals above and made exactly whenever they do not settle it.  Returns `(lo2,
/// witness)` exactly as the reference does.
fn enclose_core(v: &[Pt], eps: &Q, max_cells: usize) -> Result<(Q, Option<Pt>), String> {
    let vf = fl(v);
    let n = v.len();
    // certified vertex and edge data; if anything is not representable, intervals are off
    let vi: Option<Vec<(Iv64, Iv64)>> = v.iter().map(|p| Some((iv_q(&p.0)?, iv_q(&p.1)?))).collect();
    let di: Option<Vec<(Iv64, Iv64, Iv64)>> = vi.as_ref().map(|vi| {
        (0..n)
            .map(|i| {
                let (a, b) = (vi[i], vi[(i + 1) % n]);
                let (dx, dy) = (b.0.sub(a.0), b.1.sub(a.1));
                // exact |d|^2 enclosure from the rationals (the interval product could reach 0)
                let d = sub(&v[(i + 1) % n], &v[i]);
                let dd = iv_q(&dot(&d, &d)).unwrap_or(Iv64 { lo: f64::NAN, hi: f64::NAN });
                (dx, dy, dd)
            })
            .collect()
    });
    let use_iv = matches!((&vi, &di), (Some(_), Some(d)) if d.iter().all(|x| x.0.ok() && x.1.ok() && x.2.ok() && x.2.lo > 0.0));
    let (vi, di) = (vi.unwrap_or_default(), di.unwrap_or_default());

    let mut best2 = Q::zero();
    let mut bestp: Option<Pt> = None;
    if let Some(g) = guess_deepest(&vf, &vf, 60) {
        let p = (round_to(g.0, 9), round_to(g.1, 9));
        if inside(v, &p) {
            best2 = bd2(v, &p);
            bestp = Some(p);
        }
    }
    let one_eps = Q::one() + eps;
    // the bar sqrt_down(best2) (1 + eps) and enclosures of best2 and of the bar
    let mk_bar = |b2: &Q| -> (Q, Option<Iv64>, Option<Iv64>) {
        let bar = sqrt_down(b2) * &one_eps;
        let (bi, ri) = (iv_q(b2), iv_q(&bar));
        (bar, bi, ri)
    };
    let (mut bar, mut best_i, mut bar_i) = mk_bar(&best2);
    let (cx, cy, h) = bbox_cell(v);
    let mut cells: Vec<(Q, Q, Q)> = vec![(cx, cy, h)];
    let mut heap = BinaryHeap::new();
    heap.push(Key(0, 0));
    let mut count = 0;
    let s2 = sqrt2_up();
    let s2i = iv_q(&s2).unwrap();
    // 10^-14 rounded up: sqrt_up(x) <= sqrt(x) + 1/(den(x) 10^14) <= sqrt(x) + 10^-14
    let tol = 1.0e-14f64.next_up().next_up();
    let zero = Q::zero();
    while let Some(Key(_, idx)) = heap.pop() {
        count += 1;
        if count > max_cells {
            return Err("could not enclose the inradius; raise eps".into());
        }
        let (cx, cy, h) = std::mem::replace(&mut cells[idx], (zero.clone(), zero.clone(), zero.clone()));
        let c = (cx, cy);
        // interval data of this square (None: decide everything exactly)
        let civ = if use_iv { iv_q(&c.0).zip(iv_q(&c.1)).zip(iv_q(&h)) } else { None };
        let mut g2e: Option<Q> = None;
        let mut diag_e: Option<Q> = None;
        let (isin, g2i, diag_i) = match civ {
            Some((p, hi)) => {
                let g2i = iv_bd2(&vi, &di, p);
                let diag_i = hi.mul(s2i);
                let isin = match iv_odd(&vi, p) {
                    Some(false) => Some(false),
                    Some(true) if g2i.ok() && g2i.lo > 0.0 => Some(true),
                    _ => None,
                };
                (isin.unwrap_or_else(|| inside(v, &c)), if g2i.ok() && diag_i.ok() { Some(g2i) } else { None }, diag_i)
            }
            None => (inside(v, &c), None, Iv64::pt(f64::NAN)),
        };
        macro_rules! g2x {
            () => {{
                if g2e.is_none() {
                    g2e = Some(bd2(v, &c));
                }
                g2e.as_ref().unwrap()
            }};
        }
        macro_rules! diagx {
            () => {{
                if diag_e.is_none() {
                    diag_e = Some(&h * &s2);
                }
                diag_e.as_ref().unwrap()
            }};
        }
        // (1) outside and too far to meet P: skip
        if !isin {
            let d2i = diag_i.sqr();
            let far = match g2i {
                Some(g) if g.lo > d2i.hi => Some(true),
                Some(g) if g.hi <= d2i.lo => Some(false),
                _ => None,
            };
            let far = match far {
                Some(b) => b,
                None => {
                    let d = diagx!().clone();
                    *g2x!() > &d * &d
                }
            };
            if far {
                continue;
            }
        }
        // (2) a deeper exact witness
        if isin {
            let better = match (g2i, best_i) {
                (Some(g), Some(b)) if g.hi < b.lo => Some(false),
                _ => None,
            };
            let better = match better {
                Some(b) => b,
                None => *g2x!() > best2,
            };
            if better {
                best2 = g2x!().clone();
                bestp = Some(c.clone());
                let t = mk_bar(&best2);
                bar = t.0;
                best_i = t.1;
                bar_i = t.2;
            }
        }
        // (3) proved on this square: sqrt_up(g2) + diag <= bar
        let done = match (g2e.is_none(), g2i, bar_i) {
            (true, Some(g), Some(b)) if g.lo > 0.0 => {
                let su_lo = g.lo.sqrt().next_down();
                let su_hi = (g.hi.sqrt().next_up() + tol).next_up();
                let lhs_hi = (su_hi + diag_i.hi).next_up();
                let lhs_lo = (su_lo + diag_i.lo).next_down();
                if lhs_hi <= b.lo {
                    Some(true)
                } else if lhs_lo > b.hi {
                    Some(false)
                } else {
                    None
                }
            }
            _ => None,
        };
        let done = match done {
            Some(b) => b,
            None => {
                let d = diagx!().clone();
                sqrt_up(g2x!()) + d <= bar
            }
        };
        if done {
            continue;
        }
        let (cx, cy) = c;
        let half = &h / q(2);
        for sx in [-1, 1] {
            for sy in [-1, 1] {
                let nc = (&cx + q(sx) * &half, &cy + q(sy) * &half);
                let g = f_bd(&vf, (f(&nc.0), f(&nc.1)));
                cells.push((nc.0, nc.1, half.clone()));
                heap.push(Key(key(g), cells.len() - 1));
            }
        }
    }
    Ok((best2, bestp))
}

