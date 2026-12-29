//! sharp41: checks a certificate that the largest inscribed square and the midpoint gap of a
//! polygon are equal, S = g, exactly.  Written for the integer 41-gon of "The midpoint gap and the size of inscribed squares", Appendix B
//! (results/sharp41/gon41.poly), whose certificate is results/sharp41/gon41.cert.
//!
//! Definitions as in gapmid: rho is the inradius; for boundary points a != b with midpoint m,
//!   reachm(a, b) = min over the two boundary arcs from a to b of max_{x in the arc} |x - m|,
//!   (a, b) is admissible if reachm(a, b) >= rho,   g = inf |a - b| over admissible pairs,
//!   S = the largest side of an inscribed square,   tau' = min(sqrt2 rho, g).
//!
//! The certificate gives a threshold T, a pair of vertices (p, q), a disc, the list of inscribed
//! squares and a cover.  Everything below is decided in rational arithmetic:
//!  1. The polygon is simple.  Every listed square is a square with its four corners on the
//!     boundary, and the list is the output of the exact enumerator exact::inscribed_squares
//!     (no sliding family), so it is complete; its largest side^2 is T: S^2 = T.
//!  2. The disc (centre inside, squared distance to the boundary >= r2) gives rho >= rho_lo.
//!     |v_p - v_q|^2 = T and reachm(v_p, v_q) >= rho_hi (exact::enclose_rho): g^2 <= T.
//!  3. The cover: for every ordered pair (i, j) of distinct edges, a binary tree of cells
//!     [s0, s1] x [t0, t1] (a = the point of edge i at parameter s, b that of edge j at t),
//!     written in preorder: s / t halves the s- / t-interval; a leaf is closed by
//!       F    the squared distance of the two sub-segments is >= T (two edges of a simple polygon
//!            meet at most in a common end, so this distance is attained at an end of one of them), or
//!       A/B  on the forward (A) or backward (B) arc, with m_c the midpoint of the centre pair and
//!            dm = (da + db) / 2 the most m moves in the cell (da, db the half-lengths of the
//!            sub-segments):  max(max over the corners v of the arc of |v - m_c|, |a_c - b_c|/2 + dm) + dm < rho_lo,
//!            so no pair of the cell is admissible.
//!     Pairs on one edge have reachm = |a - b| / 2: admissible only if |a - b| >= 2 rho, and
//!     4 rho_lo^2 >= T is checked.  So every admissible pair has |a - b|^2 >= T: g^2 >= T.
//!  4. T < 2 rho_lo^2, so tau' = g.
//! Hence S^2 = g^2 = T exactly and S = tau' = g.  The four inner products u.e, -u.f (u = v_p - v_q;
//! e, f the two edges at v_p, at v_q) are printed: if they are positive, then on those four edge pairs
//! |a - b|^2 = T + 2s u.e - 2t u.f + |s e - t f|^2 >= T, equality only at (v_p, v_q); this is why
//! those cells close by F at once.
//!
//! Run from code/:
//!   sharp41 [POLY CERT]          check (defaults results/sharp41/gon41.poly results/sharp41/gon41.cert)
//!   sharp41 --make POLY CERT     write a certificate (branch and bound of gapmid with the threshold
//!                                T = S^2; the pair: two adjacent corners of the largest square that are vertices)
//! The validation block comes first; exit code 1 on any failure.
use inscribed_squares::exact::{bd2, enclose_rho, enclose_rho_witness, f, inscribed_squares, inside, is_simple, parse_poly, parse_q, seg_d2, sqrt_down, sqrt_up, Pt, Q};
use inscribed_squares::selfcheck::{poly, rat, Checks, DUMBBELL, TRI345};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn sub(a: &Pt, b: &Pt) -> Pt { (&a.0 - &b.0, &a.1 - &b.1) }
fn dot(a: &Pt, b: &Pt) -> Q { &a.0 * &b.0 + &a.1 * &b.1 }
fn d2(a: &Pt, b: &Pt) -> Q { let d = sub(a, b); dot(&d, &d) }
fn mid(a: &Pt, b: &Pt) -> Pt { ((&a.0 + &b.0) / q(2), (&a.1 + &b.1) / q(2)) }
fn point(v: &[Pt], e: usize, t: &Q) -> Pt { let (p, r) = (&v[e], &v[(e + 1) % v.len()]); (&p.0 + t * (&r.0 - &p.0), &p.1 + t * (&r.1 - &p.1)) }
fn half(x: &[Q; 2]) -> Q { (&x[0] + &x[1]) / q(2) }
fn pt_str(p: &Pt) -> String { format!("{},{}", p.0, p.1) }
fn parse_pt(s: &str) -> Result<Pt, String> { let (x, y) = s.split_once(',').ok_or(format!("bad point {s}"))?; Ok((parse_q(x)?, parse_q(y)?)) }

/// Largest squared distance from c to the corners of the forward arc (v[i+1], ..., v[j]) and of
/// the backward arc (v[i], v[i-1], ..., v[j+1]) from a point of edge i to a point of edge j.
fn arc_maxima(v: &[Pt], i: usize, j: usize, c: &Pt) -> (Q, Q) {
    let n = v.len();
    let (mut fw, mut bw) = (Q::zero(), Q::zero());
    let mut k = (i + 1) % n;
    loop { fw = fw.max(d2(&v[k], c)); if k == j { break } k = (k + 1) % n; }
    let mut k = i;
    loop { bw = bw.max(d2(&v[k], c)); if k == (j + 1) % n { break } k = (k + n - 1) % n; }
    (fw, bw)
}

/// reachm(v_p, v_q)^2: the largest distance over a polygonal arc is attained at a corner or an end.
fn reachm2_vertices(v: &[Pt], p: usize, qv: usize) -> Q {
    let h = d2(&v[p], &v[qv]) / q(4);
    let (fw, bw) = arc_maxima(v, p, qv, &mid(&v[p], &v[qv]));
    fw.max(h.clone()).min(bw.max(h))
}

struct Ctx<'a> { v: &'a [Pt], t2: Q, rho_lo: Q }

/// Does the rule r ('F', 'A' or 'B') close the cell?
fn closes(c: &Ctx, i: usize, j: usize, s: &[Q; 2], t: &[Q; 2], r: char) -> bool {
    let v = c.v;
    let (a0, a1, b0, b1) = (point(v, i, &s[0]), point(v, i, &s[1]), point(v, j, &t[0]), point(v, j, &t[1]));
    if r == 'F' {
        return seg_d2(&a0, &b0, &b1).min(seg_d2(&a1, &b0, &b1)).min(seg_d2(&b0, &a0, &a1)).min(seg_d2(&b1, &a0, &a1)) >= c.t2;
    }
    let (ac, bc) = (point(v, i, &half(s)), point(v, j, &half(t)));
    let dm = (sqrt_up(&(d2(&a0, &a1) / q(4))) + sqrt_up(&(d2(&b0, &b1) / q(4)))) / q(2);
    let half_ab = sqrt_up(&d2(&ac, &bc)) / q(2) + &dm;
    let (fw, bw) = arc_maxima(v, i, j, &mid(&ac, &bc));
    let arc = match r { 'A' => fw, 'B' => bw, _ => return false };
    sqrt_up(&arc).max(half_ab) + dm < c.rho_lo
}

/// Checks one tree (preorder tokens) over the cell; counts [closed cells, splits].
fn check(c: &Ctx, i: usize, j: usize, s: [Q; 2], t: [Q; 2], tok: &mut std::str::Chars, cnt: &mut [u64; 2]) -> Result<(), String> {
    match tok.next() {
        Some('s') => { cnt[1] += 1; let m = half(&s); check(c, i, j, [s[0].clone(), m.clone()], t.clone(), tok, cnt)?; check(c, i, j, [m, s[1].clone()], t, tok, cnt) }
        Some('t') => { cnt[1] += 1; let m = half(&t); check(c, i, j, s.clone(), [t[0].clone(), m.clone()], tok, cnt)?; check(c, i, j, s, [m, t[1].clone()], tok, cnt) }
        Some(r) if closes(c, i, j, &s, &t, r) => { cnt[0] += 1; Ok(()) }
        r => Err(format!("edges ({i}, {j}), cell s [{}, {}] t [{}, {}]: not closed by {r:?}", s[0], s[1], t[0], t[1])),
    }
}

/// Checks the whole cover: one tree for every ordered pair of distinct edges, and nothing else.
fn check_cover(c: &Ctx, cells: &BTreeMap<(usize, usize), String>) -> Result<[u64; 2], String> {
    let n = c.v.len();
    if q(4) * &c.rho_lo * &c.rho_lo < c.t2 { return Err("pairs on one edge are not closed: T > 4 rho_lo^2".into()); }
    let mut cnt = [0u64; 2];
    for i in 0..n { for j in 0..n { if i == j { continue }
        let tree = cells.get(&(i, j)).ok_or(format!("no tree for the edges ({i}, {j}): the cover is incomplete"))?;
        let mut tok = tree.chars();
        check(c, i, j, [Q::zero(), Q::one()], [Q::zero(), Q::one()], &mut tok, &mut cnt)?;
        if tok.next().is_some() { return Err(format!("edges ({i}, {j}): tokens left over")); }
    }}
    if cells.len() != n * (n - 1) { return Err("trees for edge pairs that do not exist".into()); }
    Ok(cnt)
}

/// The branch and bound of gapmid, writing the tree instead of only counting (used by --make).
fn make(c: &Ctx, i: usize, j: usize, s: [Q; 2], t: [Q; 2], depth: u32, out: &mut String) -> Result<(), String> {
    if let Some(r) = ['F', 'A', 'B'].into_iter().find(|&r| closes(c, i, j, &s, &t, r)) { out.push(r); return Ok(()); }
    if depth == 40 { return Err(format!("edges ({i}, {j}): no cover at depth 40")); }
    let v = c.v;
    if d2(&point(v, i, &s[0]), &point(v, i, &s[1])) >= d2(&point(v, j, &t[0]), &point(v, j, &t[1])) {
        out.push('s');
        make(c, i, j, [s[0].clone(), half(&s)], t.clone(), depth + 1, out)?; make(c, i, j, [half(&s), s[1].clone()], t, depth + 1, out)
    } else {
        out.push('t');
        make(c, i, j, s.clone(), [t[0].clone(), half(&t)], depth + 1, out)?; make(c, i, j, s, [half(&t), t[1].clone()], depth + 1, out)
    }
}
fn make_cover(c: &Ctx) -> Result<BTreeMap<(usize, usize), String>, String> {
    let n = c.v.len();
    let mut cells = BTreeMap::new();
    for i in 0..n { for j in 0..n { if i != j {
        let mut out = String::new();
        make(c, i, j, [Q::zero(), Q::one()], [Q::zero(), Q::one()], 0, &mut out)?;
        cells.insert((i, j), out);
    }}}
    Ok(cells)
}

/// side^2 if c0 c1 c2 c3 is a square (either orientation) with every corner on the boundary.
fn inscribed_square(v: &[Pt], c: &[Pt; 4]) -> Option<Q> {
    let n = v.len();
    let w = sub(&c[1], &c[0]);
    let ok = |r: Pt| sub(&c[2], &c[1]) == r && sub(&c[3], &c[0]) == r;
    let on = |p: &Pt| (0..n).any(|e| seg_d2(p, &v[e], &v[(e + 1) % n]).is_zero());
    let side2 = dot(&w, &w);
    (side2.is_positive() && (ok((-&w.1, w.0.clone())) || ok((w.1.clone(), -&w.0))) && c.iter().all(on)).then_some(side2)
}
fn key(c: &[Pt; 4]) -> Vec<Pt> { let mut k = c.to_vec(); k.sort(); k }

/// The listed squares are inscribed and are all of them: S^2.
fn check_squares(v: &[Pt], list: &[[Pt; 4]]) -> Result<Q, String> {
    let mut s2 = Q::zero();
    for c in list { s2 = s2.max(inscribed_square(v, c).ok_or(format!("not an inscribed square: {}", c.iter().map(pt_str).collect::<Vec<_>>().join(" ")))?); }
    let all = inscribed_squares(v);
    if !all.families.is_empty() { return Err(format!("{} sliding families: the list cannot be complete", all.families.len())); }
    let (mine, theirs): (BTreeSet<_>, BTreeSet<_>) = (list.iter().map(key).collect(), all.squares.iter().map(|s| key(&s.corners)).collect());
    if mine != theirs || mine.len() != list.len() { return Err(format!("the list ({} squares) differs from the enumeration ({} squares)", list.len(), all.squares.len())); }
    Ok(s2)
}

struct Cert { t2: Q, pair: (usize, usize), disc: (Pt, Q), squares: Vec<[Pt; 4]>, cells: BTreeMap<(usize, usize), String> }

fn read_cert(text: &str) -> Result<Cert, String> {
    let mut c = Cert { t2: Q::zero(), pair: (0, 0), disc: ((Q::zero(), Q::zero()), Q::zero()), squares: vec![], cells: BTreeMap::new() };
    for line in text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
        let w: Vec<&str> = line.split_whitespace().collect();
        let num = |k: usize| w.get(k).ok_or(format!("short line: {line}"))?.parse::<usize>().map_err(|e| format!("{e}: {line}"));
        match (w[0], w.len()) {
            ("threshold", 2) => c.t2 = parse_q(w[1])?,
            ("pair", 3) => c.pair = (num(1)?, num(2)?),
            ("disc", 3) => c.disc = (parse_pt(w[1])?, parse_q(w[2])?),
            ("square", 5) => c.squares.push([parse_pt(w[1])?, parse_pt(w[2])?, parse_pt(w[3])?, parse_pt(w[4])?]),
            ("cell", 4) => { if c.cells.insert((num(1)?, num(2)?), w[3].to_string()).is_some() { return Err(format!("two trees for one edge pair: {line}")); } }
            _ => return Err(format!("unknown line: {line}")),
        }
    }
    Ok(c)
}

fn write_cert(path: &str, poly_path: &str, v: &[Pt]) -> Result<(), String> {
    let sq = inscribed_squares(v);
    if !sq.families.is_empty() || sq.squares.is_empty() { return Err("no complete square list".into()); }
    let big = &sq.squares[0];
    let idx = |p: &Pt| v.iter().position(|x| x == p);
    let pair = (0..4).find_map(|k| Some((idx(&big.corners[k])?, idx(&big.corners[(k + 1) % 4])?))).ok_or("no side of the largest square joins two vertices")?;
    let (r2, centre) = enclose_rho_witness(v, &rat(1, 1000), 40_000_000)?;
    let c = Ctx { v, t2: big.side2.clone(), rho_lo: sqrt_down(&r2) };
    let cells = make_cover(&c)?;
    let mut s = format!("# Certificate for S = g on the polygon {poly_path}; checked by sharp41 (see README.md).\n# threshold T = S^2 = g^2\nthreshold {}\n", c.t2);
    s += &format!("# the pair (v_p, v_q): admissible, |v_p - v_q|^2 = T\npair {} {}\n# a disc in the polygon: centre, squared radius (= squared distance of the centre to the boundary)\ndisc {} {}\n", pair.0, pair.1, pt_str(&centre), bd2(v, &centre));
    s += "# every inscribed square, corners in order\n";
    for x in &sq.squares { s += &format!("square {}\n", x.corners.iter().map(pt_str).collect::<Vec<_>>().join(" ")); }
    s += "# the cover: cell i j TREE, for every ordered pair of distinct edges (a on edge i, b on edge j), preorder:\n# s / t halve the interval of a / b; F, A, B are closed cells (FAR; SHORT on the forward / backward arc)\n";
    for ((i, j), t) in &cells { s += &format!("cell {i} {j} {t}\n"); }
    std::fs::write(path, s).map_err(|e| e.to_string())
}

fn validation(v41: &[Pt], cert: &Cert) {
    let mut c = Checks::new("sharp41");
    c.library();
    let sq2 = poly("0,0;2,0;2,2;0,2");
    c.eq("reachm^2 of the opposite corners (0,0), (2,2) of the 2 x 2 square (m = (1,1); both arcs pass a corner at distance sqrt 2)", rat(2, 1), reachm2_vertices(&sq2, 0, 2));
    c.eq("reachm^2 of the adjacent corners (0,0), (2,0) of the 2 x 2 square (the straight arc: |a - b|/2 = 1)", rat(1, 1), reachm2_vertices(&sq2, 0, 1));
    let db = poly(DUMBBELL);
    c.eq("reachm^2 of the corridor ends (4,3/2), (4,5/2) of the dumbbell (m = (4,2); the short arc passes (0,0): 16 + 4)", rat(20, 1), reachm2_vertices(&db, 2, 9));
    let tri = poly(TRI345);
    let sqs = |t: &str| -> [Pt; 4] { let p = poly(t); [p[0].clone(), p[1].clone(), p[2].clone(), p[3].clone()] };
    let side = |t: &str| inscribed_square(&tri, &sqs(t)).map_or("rejected".to_string(), |x| format!("side^2 {x}"));
    c.eq("inscribed square (0,0), (12/7,0), (12/7,12/7), (0,12/7) in the 3-4-5 triangle (the square in the right angle)", "side^2 144/49".to_string(), side("0,0;12/7,0;12/7,12/7;0,12/7"));
    c.eq("NEGATIVE (0,0), (1,0), (1,1), (0,1) in the 3-4-5 triangle ((1,1) is inside, not on the boundary)", "rejected".to_string(), side("0,0;1,0;1,1;0,1"));
    c.eq("NEGATIVE the rectangle (0,0), (2,0), (2,3/2), (0,3/2) in the 3-4-5 triangle (corners on the boundary, not a square)", "rejected".to_string(), side("0,0;2,0;2,3/2;0,3/2"));
    // dumbbell: rho = 2 (the disc of radius 2 about (2,2) fills a room; the polygon lies in the strip 0 <= y <= 4),
    // g = 1 (the corridor walls; reachm of the corridor ends is sqrt 20 >= 2).
    let dc = Ctx { v: &db, t2: rat(1, 1), rho_lo: rat(2, 1) };
    match make_cover(&dc) {
        Ok(cells) => {
            let r = check_cover(&dc, &cells);
            c.case("cover of the dumbbell at T = g^2 = 1 (rho = 2): made, then checked", "accepted", &format!("{:?}", r.as_ref().map(|x| format!("{} closed cells, {} splits", x[0], x[1]))), r.is_ok());
            let up = Ctx { v: &db, t2: rat(10201, 10000), rho_lo: rat(2, 1) };
            let r = check_cover(&up, &cells);
            c.case("NEGATIVE the same cover at T = (101/100)^2 > g^2 (the corridor walls are 1 apart)", "rejected", &format!("{:?}", r), r.is_err());
            let mut cut = cells.clone();
            cut.remove(&(2, 9));
            let r = check_cover(&dc, &cut);
            c.case("NEGATIVE the same cover with the tree of the edges (2, 9) removed", "rejected", &format!("{:?}", r), r.is_err());
            let r = make_cover(&up);
            c.case("NEGATIVE no cover can be made at T = (101/100)^2 on the dumbbell", "no cover", &format!("{:?}", r.as_ref().map(|_| "a cover")), r.is_err());
        }
        Err(e) => c.case("cover of the dumbbell at T = 1", "made", &e, false),
    }
    // the polygon itself: the certificate at T + 1 must be rejected (|v_p - v_q|^2 = T and the pair is admissible)
    let disc_ok = inside(v41, &cert.disc.0) && bd2(v41, &cert.disc.0) >= cert.disc.1;
    let c41 = Ctx { v: v41, t2: &cert.t2 + Q::one(), rho_lo: sqrt_down(&cert.disc.1) };
    let r = check_cover(&c41, &cert.cells);
    c.case(&format!("NEGATIVE the certificate of the polygon checked at T + 1 = {}", &cert.t2 + Q::one()), "rejected", &format!("{:?}", r), disc_ok && r.is_err());
    c.finish();
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let read = |p: &str| -> Result<String, String> { std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}")) };
    let load = |p: &str| -> Result<Vec<Pt>, String> { parse_poly(read(p)?.lines().find(|l| !l.trim().is_empty() && !l.starts_with('#')).ok_or("empty polygon file")?) };
    if args.first().map(String::as_str) == Some("--make") {
        let (pp, cp) = (args.get(1).ok_or("usage: sharp41 --make POLY CERT")?, args.get(2).ok_or("usage: sharp41 --make POLY CERT")?);
        let v = load(pp)?;
        if !is_simple(&v) { return Err("NOT SIMPLE".into()); }
        write_cert(cp, pp, &v)?;
        println!("certificate written to {cp}; now check it: sharp41 {pp} {cp}");
        return Ok(());
    }
    let pp = args.first().map_or("results/sharp41/gon41.poly", String::as_str);
    let cp = args.get(1).map_or("results/sharp41/gon41.cert", String::as_str);
    let (v, cert) = (load(pp)?, read_cert(&read(cp)?)?);
    validation(&v, &cert);
    let n = v.len();
    let t2 = &cert.t2;
    println!("polygon {pp}: n {n}; certificate {cp}; threshold T = {t2}");
    if !is_simple(&v) { return Err("the polygon is NOT SIMPLE".into()); }
    println!("1. simple (exact)");
    let s2 = check_squares(&v, &cert.squares)?;
    let big = cert.squares.iter().find(|c| inscribed_square(&v, c).as_ref() == Some(&s2)).ok_or("no largest square")?;
    let at = |p: &Pt| v.iter().position(|x| x == p).map_or("not a vertex".into(), |k| format!("= v{k}"));
    println!("   {} inscribed squares, all checked; the list equals the exact enumeration (no sliding family): complete", cert.squares.len());
    println!("   largest square: side^2 = {s2}; corners {}", big.iter().map(|p| format!("({}) {}", pt_str(p), at(p))).collect::<Vec<_>>().join(", "));
    if s2 != *t2 { return Err(format!("S^2 = {s2} is not the threshold {t2}")); }
    println!("   S^2 = T");
    let (centre, r2) = &cert.disc;
    if !(inside(&v, centre) && bd2(&v, centre) >= *r2) { return Err("the disc does not lie in the polygon".into()); }
    let rho_lo = sqrt_down(r2);
    let eps = rat(1, 1000);
    let hi2 = enclose_rho(&v, &eps, 40_000_000)? * (Q::one() + &eps) * (Q::one() + &eps);
    println!("2. rho >= rho_lo = {:.9} (the disc about ({:.3}, {:.3}) lies in the polygon); rho^2 <= {:.6} (enclose_rho)", f(&rho_lo), f(&centre.0), f(&centre.1), f(&hi2));
    let (p, qv) = cert.pair;
    if p >= n || qv >= n { return Err("pair out of range".into()); }
    let (u, r2pq) = (sub(&v[p], &v[qv]), reachm2_vertices(&v, p, qv));
    if dot(&u, &u) != *t2 { return Err(format!("|v{p} - v{qv}|^2 = {} is not T", dot(&u, &u))); }
    if r2pq < hi2 { return Err(format!("(v{p}, v{qv}) is not proved admissible: reachm^2 = {r2pq}")); }
    println!("   pair (v{p}, v{qv}): |v{p} - v{qv}|^2 = {} = T; reachm^2 = {:.6} >= rho_hi^2: admissible, so g^2 <= T", dot(&u, &u), f(&r2pq));
    let ips: Vec<(String, Q)> = [(p, (p + 1) % n, 1), (p, (p + n - 1) % n, 1), (qv, (qv + n - 1) % n, -1), (qv, (qv + 1) % n, -1)].iter()
        .map(|&(a, b, sg)| (format!("{}u.(v{b} - v{a})", if sg < 0 { "-" } else { "" }), q(sg) * dot(&u, &sub(&v[b], &v[a])))).collect();
    println!("   inner products (u = v{p} - v{qv}): {}", ips.iter().map(|(s, x)| format!("{s} = {x}")).collect::<Vec<_>>().join(", "));
    let near: Vec<String> = [(p + n - 1) % n, p].iter().flat_map(|&i| [(qv + n - 1) % n, qv].map(|j| [(i, j), (j, i)])).flatten().map(|k| format!("({}, {}) {}", k.0, k.1, cert.cells.get(&k).map_or("-", String::as_str))).collect();
    println!("   all four positive: {}; their cells: {}", ips.iter().all(|x| x.1.is_positive()), near.join(", "));
    if !(t2 < &(q(2) * r2)) { return Err("T >= 2 rho_lo^2".into()); }
    println!("   T < 2 rho_lo^2, so tau' = min(sqrt2 rho, g) = g");
    let c = Ctx { v: &v, t2: t2.clone(), rho_lo };
    let cnt = check_cover(&c, &cert.cells)?;
    println!("3. cover: {} trees, one for every ordered pair of distinct edges; {} cells examined ({} closed, {} split); every leaf closed exactly at T: g^2 >= T", cert.cells.len(), cnt[0] + cnt[1], cnt[0], cnt[1]);
    println!("RESULT: S^2 = g^2 = {t2} exactly; S = g = tau' = sqrt {t2} = {:.9} PROVED", f(&sqrt_down(t2)));
    Ok(())
}

fn main() { if let Err(e) = run() { println!("FAIL {e}"); std::process::exit(1); } }
