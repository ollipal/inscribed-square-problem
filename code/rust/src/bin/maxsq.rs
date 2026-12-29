//! maxsq "poly" ... : the largest squared side over ALL inscribed squares of a polygon, one-parameter families included.
//! Opposite corners a (side i), c (side k), i <= k; b, d = (a+c)/2 +- J(c-a)/2 are affine in the two side parameters (s,t).
//! The conditions "b on side j", "d on side l" cut out a convex polygon in [0,1]^2; |c-a|^2 is convex, so its maximum is at
//! an extreme point, and every extreme point is the meeting point of two active constraint lines.  Exact rational arithmetic.
use inscribed_squares::exact::{f, inscribed_squares, is_simple, parse_poly, Pt, Q};
use num_traits::{One, Zero};
type L = [Q; 3]; // u s + v t + w
fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn ev(l: &L, s: &Q, t: &Q) -> Q { &l[0] * s + &l[1] * t + &l[2] }
fn maxsq(v: &[Pt]) -> (Q, Vec<[Pt; 4]>, u64) {
    let n = v.len();
    let e: Vec<Pt> = (0..n).map(|i| { let w = &v[(i + 1) % n]; (&w.0 - &v[i].0, &w.1 - &v[i].1) }).collect();
    let (mut best, mut arg, mut pts) = (Q::zero(), vec![], 0u64);
    let h = Q::one() / q(2);
    for i in 0..n { for k in i..n {
        let ax: L = [e[i].0.clone(), Q::zero(), v[i].0.clone()]; let ay: L = [e[i].1.clone(), Q::zero(), v[i].1.clone()];
        let cx: L = [Q::zero(), e[k].0.clone(), v[k].0.clone()]; let cy: L = [Q::zero(), e[k].1.clone(), v[k].1.clone()];
        let lin = |f: &dyn Fn(usize) -> Q| -> L { [f(0), f(1), f(2)] };
        // J(x,y) = (-y,x); b = m + J(c-a)/2, d = m - J(c-a)/2
        let bx = lin(&|r| (&ax[r] + &cx[r] - &cy[r] + &ay[r]) * &h); let by = lin(&|r| (&ay[r] + &cy[r] + &cx[r] - &ax[r]) * &h);
        let dx = lin(&|r| (&ax[r] + &cx[r] + &cy[r] - &ay[r]) * &h); let dy = lin(&|r| (&ay[r] + &cy[r] - &cx[r] + &ax[r]) * &h);
        let on = |px: &L, py: &L, j: usize| -> (L, L, L) { // zero line, >= 0, >= 0
            let z = lin(&|r| &px[r] * &e[j].1 - &py[r] * &e[j].0);
            let zc = &v[j].0 * &e[j].1 - &v[j].1 * &e[j].0;
            let d = lin(&|r| &px[r] * &e[j].0 + &py[r] * &e[j].1);
            let dc = &v[j].0 * &e[j].0 + &v[j].1 * &e[j].1;
            let len = &e[j].0 * &e[j].0 + &e[j].1 * &e[j].1;
            let (mut z, mut lo) = (z, d.clone()); z[2] -= zc; lo[2] -= &dc;
            let hi: L = [-&d[0], -&d[1], &len + &dc - &d[2]];
            (z, lo, hi)
        };
        let bs: Vec<_> = (0..n).map(|j| on(&bx, &by, j)).collect();
        let ds: Vec<_> = (0..n).map(|j| on(&dx, &dy, j)).collect();
        let boxl: [L; 4] = [[q(1), q(0), q(0)], [q(-1), q(0), q(1)], [q(0), q(1), q(0)], [q(0), q(-1), q(1)]];
        for j in 0..n { for l in 0..n {
            let eq = [&bs[j].0, &ds[l].0];
            let ge = [&bs[j].1, &bs[j].2, &ds[l].1, &ds[l].2, &boxl[0], &boxl[1], &boxl[2], &boxl[3]];
            let all: Vec<&L> = eq.iter().chain(ge.iter()).copied().collect();
            for p in 0..all.len() { for r in p + 1..all.len() {
                let (g, m) = (all[p], all[r]);
                let det = &g[0] * &m[1] - &g[1] * &m[0];
                if det.is_zero() { continue }
                let s = (&g[1] * &m[2] - &g[2] * &m[1]) / &det; let t = (&g[2] * &m[0] - &g[0] * &m[2]) / &det;
                if eq.iter().any(|x| !ev(x, &s, &t).is_zero()) || ge.iter().any(|x| ev(x, &s, &t) < Q::zero()) { continue }
                pts += 1;
                let (px, py) = (ev(&cx, &s, &t) - ev(&ax, &s, &t), ev(&cy, &s, &t) - ev(&ay, &s, &t));
                let side2 = (&px * &px + &py * &py) * &h;
                if side2 > best { best = side2.clone(); arg.clear(); }
                if side2 == best && !best.is_zero() { let c4 = [(ev(&ax, &s, &t), ev(&ay, &s, &t)), (ev(&bx, &s, &t), ev(&by, &s, &t)), (ev(&cx, &s, &t), ev(&cy, &s, &t)), (ev(&dx, &s, &t), ev(&dy, &s, &t))]; if !arg.contains(&c4) { arg.push(c4); } }
            }}
        }}
    }}
    (best, arg, pts)
}
fn main() {
    let known = [("triangle 13-14-15", "0,0;14,0;5,12", "4769856/113569"), ("right triangle 3-4-5", "0,0;4,0;0,3", "144/49"), ("unit square (families)", "0,0;1,0;1,1;0,1", "1"), ("rectangle 10 x 1 (families)", "0,0;10,0;10,1;0,1", "1")];
    for (nm, p, x) in known { let v = parse_poly(p).unwrap(); let (b, _, _) = maxsq(&v); let ok = b == inscribed_squares::exact::parse_q(x).unwrap(); println!("validation: {nm}: expected side^2 {x}, got {b}: {}", if ok { "PASS" } else { "FAIL" }); assert!(ok); }
    // negative case: a quadrilateral whose isolated squares are listed completely by the independent enumerator
    let v = parse_poly("0,0;7,1;5,6;-1,4").unwrap(); let r = inscribed_squares(&v); let m = r.squares.iter().map(|s| s.side2.clone()).max().unwrap_or(q(0));
    let (b, _, _) = maxsq(&v); println!("validation: quadrilateral, independent enumerator: {m}, got {b}, families {}: {}", r.families.len(), if m == b { "PASS" } else { "FAIL" }); assert!(m == b);
    assert!(!is_simple(&parse_poly("0,0;1,1;1,0;0,1").unwrap())); println!("validation: NEGATIVE bow-tie is refused: PASS");
    for a in std::env::args().skip(1) {
        let v = parse_poly(&a).unwrap(); if !is_simple(&v) { println!("NOT SIMPLE"); continue }
        let (b, arg, pts) = maxsq(&v);
        println!("n {}: largest side^2 = {b}  (side {:.9}), {pts} extreme points", v.len(), f(&b).sqrt());
        for c in arg.iter().take(12) { println!("  square {}", c.iter().map(|p| format!("({},{})", p.0, p.1)).collect::<Vec<_>>().join(" ")); }
    }
}
