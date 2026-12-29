// Pictures of "What a Jordan curve without inscribed squares must look like".
// Build and run:  rustc -O figures.rs -o figures && ./figures OUTDIR
// Writes fig1.tikz (curve with a singular point, and zoom), fig4.tikz (two steps of the construction with a
// quarter turn) and readme-figure.svg.  All coordinates are integers (unit 10^-4 cm).  Before anything is written
// the program checks in integer arithmetic that every drawn closed polygon is simple and that the four corners
// of each drawn square are vertices of the polygon and form a square.
use std::f64::consts::PI;
use std::fmt::Write as _;
use std::fs;

type P = (i64, i64);
const U: f64 = 10000.0;

fn r(x: f64, y: f64) -> P { ((x * U).round() as i64, (y * U).round() as i64) }

fn orient(a: P, b: P, c: P) -> i32 {
    let d = (b.0 - a.0) as i128 * (c.1 - a.1) as i128 - (b.1 - a.1) as i128 * (c.0 - a.0) as i128;
    d.signum() as i32
}
fn on(a: P, b: P, c: P) -> bool {
    orient(a, b, c) == 0 && c.0 >= a.0.min(b.0) && c.0 <= a.0.max(b.0) && c.1 >= a.1.min(b.1) && c.1 <= a.1.max(b.1)
}
fn meet(a: P, b: P, c: P, d: P) -> bool {
    let (o1, o2, o3, o4) = (orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b));
    (o1 * o2 < 0 && o3 * o4 < 0) || on(a, b, c) || on(a, b, d) || on(c, d, a) || on(c, d, b)
}
/// exact test: closed polygon without self-intersection
fn simple(v: &[P]) -> bool {
    let n = v.len();
    for i in 0..n {
        let (a, b) = (v[i], v[(i + 1) % n]);
        if a == b { return false; }
        for j in i + 1..n {
            let (c, d) = (v[j], v[(j + 1) % n]);
            if j == i + 1 {
                if on(a, b, d) || on(c, d, a) { return false; }
            } else if (j + 1) % n == i {
                if on(a, b, c) || on(c, d, b) { return false; }
            } else if meet(a, b, c, d) { return false; }
        }
    }
    true
}
/// exact test: four points are the corners of a square, in this order
fn square(q: &[P; 4]) -> bool {
    let v = (q[1].0 - q[0].0, q[1].1 - q[0].1);
    let w = (q[3].0 - q[0].0, q[3].1 - q[0].1);
    v != (0, 0) && ((w.0 == -v.1 && w.1 == v.0) || (w.0 == v.1 && w.1 == -v.0))
        && q[2] == (q[1].0 + w.0, q[1].1 + w.1)
}

/// Double spiral about (cx,cy) from (cx-s,cy) to (cx+s,cy): r = s(1-t), angle 2 pi n t, then the half turn of it.
fn spiral(cx: f64, cy: f64, s: f64, n: f64, per: usize) -> Vec<P> {
    let m = (n * per as f64).ceil() as usize;
    let mut a = vec![];
    for i in 0..m {
        let t = i as f64 / m as f64;
        let (rr, th) = (s * (1.0 - t), 2.0 * PI * n * t);
        a.push((-rr * th.cos(), rr * th.sin()));
    }
    let mut out: Vec<P> = a.iter().map(|p| r(cx + p.0, cy + p.1)).collect();
    out.push(r(cx, cy));
    out.extend(a.iter().rev().map(|p| r(cx - p.0, cy - p.1)));
    out
}

fn catmull(p: &[(f64, f64)], k: usize) -> Vec<P> {
    // open Catmull-Rom curve from p[1] to p[len-2]
    let mut o = vec![];
    for i in 1..p.len() - 2 {
        for j in 0..k {
            let t = j as f64 / k as f64;
            let f = |a: f64, b: f64, c: f64, d: f64| {
                0.5 * (2.0 * b + (c - a) * t + (2.0 * a - 5.0 * b + 4.0 * c - d) * t * t + (3.0 * b - a - 3.0 * c + d) * t * t * t)
            };
            o.push(r(f(p[i - 1].0, p[i].0, p[i + 1].0, p[i + 2].0), f(p[i - 1].1, p[i].1, p[i + 1].1, p[i + 2].1)));
        }
    }
    o.push(r(p[p.len() - 2].0, p[p.len() - 2].1));
    o
}

fn tikz(v: &[P], closed: bool, map: &dyn Fn(P) -> (f64, f64)) -> String {
    let mut s = String::new();
    for (i, p) in v.iter().enumerate() {
        let (x, y) = map(*p);
        write!(s, "{}({:.3},{:.3})", if i > 0 { "--" } else { "" }, x, y).unwrap();
        if i % 9 == 8 { s.push('\n'); }
    }
    if closed { s.push_str("--cycle"); }
    s
}
fn svg(v: &[P], closed: bool, map: &dyn Fn(P) -> (f64, f64)) -> String {
    let mut s = String::from("M");
    for p in v { let (x, y) = map(*p); write!(s, "{:.2} {:.2} ", x, y).unwrap(); }
    if closed { s.push('Z'); }
    s
}

/// rectangular path from the centre outwards, 'j' turns, in units; the last vertex is (-(2j+2), 0)
fn rect(j: i64) -> Vec<(i64, i64)> {
    let mut v = vec![(0, 0)];
    for k in 1..=2 * j {
        let sg = if k % 2 == 1 { 1 } else { -1 };
        // on x = sg*k, then on y = sg*k
        let prev = if k == 1 { 0 } else { -sg * (k - 1) };
        v.push((sg * k, prev));
        if k < 2 * j { v.push((sg * k, sg * k)); }
    }
    v.push((-2 * j, 0));
    v.push((-(2 * j + 2), 0));
    v
}

/// replace the piece of side 'i' of v about its point m by a rectangular double spiral with unit h (integers)
fn insert(v: &[P], i: usize, m: P, h: i64, j: i64) -> Vec<P> {
    let (a, b) = (v[i], v[(i + 1) % v.len()]);
    let u = ((b.0 - a.0).signum(), (b.1 - a.1).signum()); // sides are parallel to the axes
    let q = rect(j);
    let put = |p: (i64, i64)| (m.0 + h * (p.0 * u.0 - p.1 * u.1), m.1 + h * (p.0 * u.1 + p.1 * u.0));
    let mut w: Vec<P> = v[..=i].to_vec();
    for p in q.iter().rev() { w.push(put(*p)); }
    for p in q.iter().skip(1) { w.push(put((-p.0, -p.1))); }
    w.extend_from_slice(&v[i + 1..]);
    w
}

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| ".".into());
    // ---- validation of the exact tests on known answers, with negative cases
    assert!(simple(&[(0, 0), (2, 0), (2, 2), (0, 2)]));
    assert!(!simple(&[(0, 0), (2, 2), (2, 0), (0, 2)]));
    assert!(!simple(&[(0, 0), (4, 0), (2, 0), (2, 3)]));
    assert!(square(&[(0, 0), (3, 1), (2, 4), (-1, 3)]));
    assert!(!square(&[(0, 0), (3, 1), (2, 4), (-1, 2)]));
    println!("validation of the exact tests: passed");

    // ---- Figure 1
    let y0 = 6.6;
    let p = 4.6;
    let (s0, n0) = (0.66, 1.5);
    let c = 3.4;
    let mut v: Vec<P> = vec![];
    let mut spirals: Vec<Vec<P>> = vec![];
    for k in 0..2 {
        let s = s0 / f64::powi(2.0, k);
        let n = n0 * f64::powi(4.0, k);
        let sp = spiral(p - c * s, y0, s, n, if k == 0 { 60 } else { 26 });
        v.extend(&sp);
        spirals.push(sp);
    }
    v.push(r(p, y0));
    let q = [r(0.5, 5.4), r(1.1, 0.6), r(5.9, 1.2), r(5.3, 6.0)];
    assert!(square(&q));
    let base = [(3.6, 6.6), (4.85, 6.6), (5.3, 6.0), (5.3, 4.9), (5.65, 3.7), (5.65, 2.4), (5.9, 1.2), (4.8, 0.35), (3.4, 0.6),
        (2.2, 0.35), (1.1, 0.6), (0.7, 1.9), (0.75, 3.1), (0.4, 4.2), (0.5, 5.4), (0.75, 6.45), (1.45, 6.6), (2.4, 6.6)];
    let b = catmull(&base, 14);
    v.extend(&b);
    for z in &q { assert!(v.contains(z)); }
    assert!(simple(&v));
    println!("Figure 1: simple closed polygon with {} vertices, inscribed square verified", v.len());
    // lens: centre (lx,ly) in the picture, real centre (p-0.62, y0), real radius 0.85
    let (lx, ly, z, rc) = (9.0, 4.4, 3.6, 0.80);
    let cx = p - 0.67;
    let id = |a: P| (a.0 as f64 / U, a.1 as f64 / U);
    let zoom = move |a: P| (lx + z * (a.0 as f64 / U - cx), ly + z * (a.1 as f64 / U - y0));
    let rl = z * rc;
    // coarse outline in the overview: spirals 0 and 1 as lines, 2 and 3 as grey discs
    let mut f = String::new();
    let line0: Vec<P> = b.iter().cloned().chain(spirals[0].iter().cloned()).chain(spirals[1].iter().cloned())
        .chain([r(p, y0)]).collect();
    // the base part is thick, the spirals are thin
    let thick: Vec<P> = [r(p, y0)].iter().cloned().chain(b.iter().cloned()).chain([spirals[0][0]]).collect();
    writeln!(f, "\\draw[line width=1.2pt,line join=round] {};", tikz(&thick, false, &id)).unwrap();
    writeln!(f, "\\draw[line width=0.6pt,line join=round] {}--({:.3},{:.3});", tikz(&spirals[0], false, &id), id(spirals[1][0]).0, y0).unwrap();
    writeln!(f, "\\draw[line width=0.2pt,line join=round] {}--({:.3},{:.3});", tikz(&spirals[1], false, &id), p, y0).unwrap();
    let _ = line0;
    for k in 2..6 {
        let s = s0 / f64::powi(2.0, k);
        writeln!(f, "\\fill[black!60] ({:.4},{:.4}) circle ({:.4});", p - c * s, y0, s).unwrap();
    }
    writeln!(f, "\\draw[outC,line width=1pt] {};", tikz(&q, true, &id)).unwrap();
    for a in &q { let w = id(*a); writeln!(f, "\\fill[outC] ({:.3},{:.3}) circle (0.075);", w.0, w.1).unwrap(); }
    writeln!(f, "\\fill ({p:.3},{y0:.3}) circle (0.05) node[above=1pt]{{$p$}};").unwrap();
    // lens
    writeln!(f, "\\draw[discC,line width=0.6pt] ({cx:.3},{y0:.3}) circle ({rc:.3});").unwrap();
    // common outer tangents of the two circles
    let (dx, dy) = (lx - cx, ly - y0);
    let d = (dx * dx + dy * dy).sqrt();
    let al = ((rc - rl) / d).acos();
    let ph = dy.atan2(dx);
    let mut tang = vec![];
    for sg in [1.0, -1.0] {
        let a = ph + sg * al;
        tang.push(((cx + rc * a.cos(), y0 + rc * a.sin()), (lx + rl * a.cos(), ly + rl * a.sin())));
    }
    for t in &tang { writeln!(f, "\\draw[discC,line width=0.4pt] ({:.3},{:.3})--({:.3},{:.3});", t.0 .0, t.0 .1, t.1 .0, t.1 .1).unwrap(); }
    writeln!(f, "\\begin{{scope}}\\clip ({lx:.3},{ly:.3}) circle ({rl:.3});\\fill[white] ({lx:.3},{ly:.3}) circle ({rl:.3});").unwrap();
    let e = |x: f64| zoom(r(x, y0));
    writeln!(f, "\\draw[line width=1.2pt] ({:.3},{:.3})--({:.3},{:.3});", e(p - c * s0 + s0).0, ly, e(p - c * s0 / 2.0 - s0 / 2.0).0, ly).unwrap();
    writeln!(f, "\\draw[line width=1.2pt] ({:.3},{:.3})--({:.3},{:.3});", e(p).0, ly, e(p + 0.3).0, ly).unwrap();
    writeln!(f, "\\draw[line width=0.5pt,line join=round] {}--({:.3},{:.3});", tikz(&spirals[1], false, &zoom), e(p).0, ly).unwrap();
    writeln!(f, "\\draw[line width=0.6pt] ({:.3},{:.3})--({:.3},{:.3});", e(p - c * s0 / 2.0 + s0 / 2.0).0, ly, e(p).0, ly).unwrap();
    for k in 2..7 {
        let s = s0 / f64::powi(2.0, k);
        writeln!(f, "\\fill[black!60] ({:.4},{:.4}) circle ({:.4});", e(p - c * s).0, ly, s * z).unwrap();
    }
    writeln!(f, "\\end{{scope}}\\draw[discC,line width=0.9pt] ({lx:.3},{ly:.3}) circle ({rl:.3});").unwrap();
    writeln!(f, "\\fill ({:.3},{ly:.3}) circle (0.07) node[above=1pt]{{$p$}};", e(p).0).unwrap();
    // a close pair: two points of the incoming half of spiral 1 one turn apart, on the ray that points up
    let s1 = s0 / 2.0;
    let n1 = n0 * 4.0;
    let pt = |t: f64| { let (rr, th) = (s1 * (1.0 - t), 2.0 * PI * n1 * t); r(p - c * s1 - rr * th.cos(), y0 + rr * th.sin()) };
    let (a1, a2) = (pt(0.25 / n1), pt(1.25 / n1));
    let (za, zb) = (zoom(a1), zoom(a2));
    writeln!(f, "\\draw[famC,line width=1.1pt,line join=round] {};",
        tikz(&(0..=60).map(|i| pt((0.25 + i as f64 / 60.0) / n1)).collect::<Vec<_>>(), false, &zoom)).unwrap();
    for (w, nm, sg) in [(za, "a", -1.0), (zb, "b", 1.0)] {
        writeln!(f, "\\draw[famC,line width=0.4pt] ({0:.3},{1:.3})--({2:.3},{3:.3}) node[above=-1pt]{{$\\scriptstyle {nm}$}};\\fill[famC] ({0:.3},{1:.3}) circle (0.06);", w.0, w.1, w.0 + sg * 0.3, za.1 + 0.28).unwrap();
    }
    fs::write(format!("{out}/fig1.tikz"), &f).unwrap();

    // ---- README figure, viewBox 472 x 412
    let k = 39.0;
    let (ox, oy) = (4.0, 358.0);
    let sm = |w: (f64, f64)| (ox + k * w.0, oy - k * w.1);
    let ids = |a: P| sm(id(a));
    let zs = |a: P| sm(zoom(a));
    let mut g = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" font-family=\"serif\" font-style=\"italic\" font-size=\"17\">\n<rect width=\"472\" height=\"412\" fill=\"#fff\"/>\n");
    let path = |d: String, col: &str, w: f64| format!("<path d=\"{d}\" fill=\"none\" stroke=\"{col}\" stroke-width=\"{w}\" stroke-linejoin=\"round\"/>\n");
    g += &path(svg(&thick, false, &ids), "#000", 1.8);
    g += &path(svg(&spirals[0], false, &ids), "#000", 0.9);
    g += &path(svg(&spirals[1], false, &ids), "#000", 0.3);
    g += &path(svg(&[*spirals[0].last().unwrap(), spirals[1][0]], false, &ids), "#000", 1.8);
    g += &path(svg(&[*spirals[1].last().unwrap(), r(p, y0)], false, &ids), "#000", 0.9);
    for kk in 2..6 {
        let s = s0 / f64::powi(2.0, kk);
        let w = sm((p - c * s, y0));
        write!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"{:.2}\" fill=\"#666\"/>\n", w.0, w.1, s * k).unwrap();
    }
    g += &path(svg(&q, true, &ids), "#D1342F", 1.8);
    for a in &q { let w = ids(*a); write!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"3.4\" fill=\"#D1342F\"/>\n", w.0, w.1).unwrap(); }
    let w = sm((cx, y0));
    write!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"{:.2}\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1\"/>\n", w.0, w.1, rc * k).unwrap();
    for t in &tang {
        let (a, b) = (sm(t.0), sm(t.1));
        write!(g, "<path d=\"M{:.2} {:.2} L{:.2} {:.2}\" stroke=\"#2A7DE1\" stroke-width=\"0.7\"/>\n", a.0, a.1, b.0, b.1).unwrap();
    }
    let l = sm((lx, ly));
    write!(g, "<clipPath id=\"c\"><circle cx=\"{0:.2}\" cy=\"{1:.2}\" r=\"{2:.2}\"/></clipPath>\n<circle cx=\"{0:.2}\" cy=\"{1:.2}\" r=\"{2:.2}\" fill=\"#fff\"/>\n<g clip-path=\"url(#c)\">\n", l.0, l.1, rl * k).unwrap();
    g += &path(svg(&[*spirals[0].last().unwrap(), spirals[1][0]], false, &zs), "#000", 1.8);
    g += &path(svg(&[r(p, y0), r(p + 0.3, y0)], false, &zs), "#000", 1.8);
    g += &path(svg(&spirals[1], false, &zs), "#000", 0.8);
    g += &path(svg(&[*spirals[1].last().unwrap(), r(p, y0)], false, &zs), "#000", 1.0);
    for kk in 2..7 {
        let s = s0 / f64::powi(2.0, kk);
        let w = sm((e(p - c * s).0, ly));
        write!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"{:.2}\" fill=\"#666\"/>\n", w.0, w.1, s * z * k).unwrap();
    }
    g += &path(svg(&(0..=60).map(|i| pt((0.25 + i as f64 / 60.0) / n1)).collect::<Vec<_>>(), false, &zs), "#7A3DB8", 1.8);
    g += "</g>\n";
    write!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"{:.2}\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1.4\"/>\n", l.0, l.1, rl * k).unwrap();
    for w in [za, zb] { let w = sm(w); write!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"2.8\" fill=\"#7A3DB8\"/>\n", w.0, w.1).unwrap(); }
    for w in [sm((p, y0)), sm((e(p).0, ly))] {
        write!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"2.8\"/>\n<text x=\"{:.2}\" y=\"{:.2}\">p</text>\n", w.0, w.1, w.0 - 4.0, w.1 - 9.0).unwrap();
    }
    g += "</svg>\n";
    fs::write(format!("{out}/readme-figure.svg"), &g).unwrap();

    // ---- Figure 4: the square, then rectangular double spirals, with a quarter turn
    let a = 30000i64;
    let rot = |p: P| (-p.1, p.0);
    // one quarter: from (a,-a) to (a,a) upwards; steps are applied to this side and rotated
    let mut side: Vec<P> = vec![(a, -a), (a, a)];
    side = insert_open(&side, 0, (a, 0), 3000, 2);
    let first = side.clone();
    // second step: smaller double spirals at the midpoints of all sufficiently long sides
    let mut w: Vec<P> = vec![];
    for i in 0..side.len() - 1 {
        let (x, y) = (side[i], side[i + 1]);
        let len = (x.0 - y.0).abs() + (x.1 - y.1).abs();
        let m = ((x.0 + y.0) / 2, (x.1 + y.1) / 2);
        w.push(x);
        let near_centre = m == (a, 0);
        if len >= 9000 && !near_centre {
            let h = if len == 12000 && x.0 == a && y.0 == a { 900 } else { 330 };
            let j = if h == 900 { 2 } else { 1 };
            let t = insert_open(&[x, y], 0, m, h, j);
            w.extend_from_slice(&t[1..t.len() - 1]);
        }
    }
    w.push(*side.last().unwrap());
    let full = |s: &[P]| -> Vec<P> {
        let mut o = vec![];
        let mut q: Vec<P> = s.to_vec();
        for _ in 0..4 { o.extend_from_slice(&q[..q.len() - 1]); q = q.iter().map(|p| rot(*p)).collect(); }
        o
    };
    let (f1, f2) = (full(&first), full(&w));
    assert!(simple(&f1) && simple(&f2));
    let z0 = (a + 2 * 3000, 2 * 3000 + 0);
    let _ = z0;
    // corner of the square: the outermost vertex of the first spiral that lies on the drawn curve
    let zc = *f1.iter().max_by_key(|p| p.0 * 10 + p.1).unwrap();
    let qs = [zc, rot(zc), rot(rot(zc)), rot(rot(rot(zc)))];
    assert!(square(&qs));
    for t in &qs { assert!(f2.contains(t)); }
    println!("Figure 4: simple closed polygons with {} and {} vertices, inscribed square verified", f1.len(), f2.len());
    let sc = 0.62;
    let m1 = move |p: P| (sc * p.0 as f64 / U, sc * p.1 as f64 / U);
    let mut f = String::new();
    writeln!(f, "\\draw[line width=0.45pt] {};", tikz(&f2, true, &m1)).unwrap();
    writeln!(f, "\\draw[outC,line width=0.9pt] {};", tikz(&qs, true, &m1)).unwrap();
    for t in &qs { let w = m1(*t); writeln!(f, "\\fill[outC] ({:.3},{:.3}) circle (0.07);", w.0, w.1).unwrap(); }
    let z2 = 2.0;
    let (gx, gy) = (7.0, 0.0);
    let m2 = move |p: P| (gx + z2 * (p.0 - a) as f64 / U, gy + z2 * p.1 as f64 / U);
    writeln!(f, "\\draw[discC,line width=0.5pt] ({:.3},0) circle ({:.3});", m1((a, 0)).0, sc * 1.55).unwrap();
    writeln!(f, "\\begin{{scope}}\\clip ({gx},{gy}) circle ({:.3});", z2 * 1.55).unwrap();
    let un = |p: P| (a - 3000 * p.1, 3000 * p.0); // units of the first double spiral
    let wide: Vec<P> = [(1, 1), (-2, 1), (-2, -2), (3, -2), (3, 3)].iter().map(|p| un(*p)).collect();
    for t in &wide { assert!(f2.contains(t)); }
    writeln!(f, "\\draw[famC!45,line width=3pt,line join=round] {};", tikz(&wide, false, &m2)).unwrap();
    writeln!(f, "\\draw[line width=0.5pt] {};", tikz(&w, false, &m2)).unwrap();
    writeln!(f, "\\end{{scope}}\\draw[discC,line width=0.8pt] ({gx},{gy}) circle ({:.3});", z2 * 1.55).unwrap();
    for (t, nm, pos) in [(wide[0], "a", "below right"), (wide[4], "b", "below left")] {
        let w = m2(t);
        writeln!(f, "\\fill[famC] ({:.3},{:.3}) circle (0.07) node[{pos}=-1pt]{{$\\scriptstyle {nm}$}};", w.0, w.1).unwrap();
    }
    let c = m2((a, 0));
    writeln!(f, "\\fill ({:.3},{:.3}) circle (0.05);", c.0, c.1).unwrap();
    fs::write(format!("{out}/fig4.tikz"), &f).unwrap();
}

/// the same as insert, for an open polygonal path
fn insert_open(v: &[P], i: usize, m: P, h: i64, j: i64) -> Vec<P> { insert(v, i, m, h, j) }
