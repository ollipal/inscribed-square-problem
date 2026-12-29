// Figures of "Inscribed squares near a spiral point".   Build: rustc -O figures.rs ; run: ./figures OUTDIR
// Writes fig_arm.tex, fig_lift.tex, fig_nested.tex (tikz code, pasted into the paper) and readme-figure.svg.
//
// The arm is a polygonal path whose vertices have integer coordinates (unit 1e-5).  Floating point is used to choose the
// vertices and to guess squares.  Everything that the captions claim is decided in integers:
//   (a) the polygon is simple (all pairs of edges);
//   (b) a square with one vertex on each of four given edges: the four linear equations are solved by Cramer's rule in i128,
//       and it is checked that each vertex lies in the relative interior of its edge;
//   (c) 1 <= theta*r^2 <= 9/8 on the whole polygon, theta = argument in turns: r^2 is computed exactly, theta is enclosed in an
//       interval of fixed-point numbers with a proved error bound (module band).
// Validation blocks with known answers, some of them negative, are printed first; the program aborts if one fails.
use std::fmt::Write as _;
use std::fs;
type P = (i64, i64);
const U: f64 = 1e5; // units per 1

fn orient(a: P, b: P, c: P) -> i128 {
    (b.0 - a.0) as i128 * (c.1 - a.1) as i128 - (b.1 - a.1) as i128 * (c.0 - a.0) as i128
}
fn on_box(a: P, b: P, c: P) -> bool {
    c.0 >= a.0.min(b.0) && c.0 <= a.0.max(b.0) && c.1 >= a.1.min(b.1) && c.1 <= a.1.max(b.1)
}
fn meet(a: P, b: P, c: P, d: P) -> bool {
    let (o1, o2, o3, o4) = (orient(a, b, c).signum(), orient(a, b, d).signum(), orient(c, d, a).signum(), orient(c, d, b).signum());
    if o1 != o2 && o3 != o4 { return true; }
    (o1 == 0 && on_box(a, b, c)) || (o2 == 0 && on_box(a, b, d)) || (o3 == 0 && on_box(c, d, a)) || (o4 == 0 && on_box(c, d, b))
}
fn simple(v: &[P]) -> bool {
    let n = v.len() - 1;
    for i in 0..n {
        if v[i] == v[i + 1] { return false; }
        if i + 1 < n {
            // consecutive edges: only the common vertex
            if orient(v[i], v[i + 1], v[i + 2]) == 0 {
                let dot = (v[i].0 - v[i + 1].0) as i128 * (v[i + 2].0 - v[i + 1].0) as i128 + (v[i].1 - v[i + 1].1) as i128 * (v[i + 2].1 - v[i + 1].1) as i128;
                if dot > 0 { return false; }
            }
        }
        for j in i + 2..n { if meet(v[i], v[i + 1], v[j], v[j + 1]) { return false; } }
    }
    true
}
fn det3(m: &[[i128; 3]; 3]) -> i128 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn det4(m: &[[i128; 4]; 4]) -> i128 {
    let mut s = 0;
    for c in 0..4 {
        let mut k = [[0i128; 3]; 3];
        for i in 1..4 { let mut q = 0; for j in 0..4 { if j != c { k[i - 1][q] = m[i][j]; q += 1; } } }
        s += if c % 2 == 0 { 1 } else { -1 } * m[0][c] * det3(&k);
    }
    s
}
/// Square z_k = m + i^k d with z_k on the line through the k-th edge.  Returns (vertices as fractions num/den), or None if the
/// system is singular, d = 0, or some vertex is not in the relative interior of its edge.
fn square_on(e: &[(P, P); 4]) -> Option<([(i128, i128); 4], i128)> {
    // rows: a z = c with z = (mx,my) + i^k (dx,dy)
    let mut a = [[0i128; 4]; 4];
    let mut c = [0i128; 4];
    for k in 0..4 {
        let (p, q) = e[k];
        let (nx, ny) = ((q.1 - p.1) as i128, (p.0 - q.0) as i128);
        // i^k d: k=0 (dx,dy), 1 (-dy,dx), 2 (-dx,-dy), 3 (dy,-dx)
        let (cx, cy) = match k { 0 => (nx, ny), 1 => (ny, -nx), 2 => (-nx, -ny), _ => (-ny, nx) };
        a[k] = [nx, ny, cx, cy];
        c[k] = nx * p.0 as i128 + ny * p.1 as i128;
    }
    let mut d = det4(&a);
    if d == 0 { return None; }
    let mut x = [0i128; 4];
    for j in 0..4 { let mut b = a; for i in 0..4 { b[i][j] = c[i]; } x[j] = det4(&b); }
    if d < 0 { d = -d; for j in 0..4 { x[j] = -x[j]; } }
    if x[2] == 0 && x[3] == 0 { return None; }
    let (mx, my, dx, dy) = (x[0], x[1], x[2], x[3]);
    let z = [(mx + dx, my + dy), (mx - dy, my + dx), (mx - dx, my - dy), (mx + dy, my - dx)];
    for k in 0..4 {
        let (p, q) = e[k];
        // exact incidence, and 0 < (z-p).(q-p) < |q-p|^2
        let (ex, ey) = ((q.0 - p.0) as i128, (q.1 - p.1) as i128);
        let (wx, wy) = (z[k].0 - d * p.0 as i128, z[k].1 - d * p.1 as i128);
        assert_eq!(wx * ey - wy * ex, 0);
        let t = wx * ex + wy * ey;
        if t <= 0 || t >= d * (ex * ex + ey * ey) { return None; }
    }
    Some((z, d))
}
fn validate() {
    // four edges through the vertices (±3,±3) of a square
    let e = [((2, 1), (5, 7)), ((-5, 3), (-1, 3)), ((-3, -4), (-3, 0)), ((1, -3), (9, -3))];
    let (z, d) = square_on(&e).expect("known square");
    assert_eq!([z[0], z[1], z[2], z[3]], [(3 * d, 3 * d), (-3 * d, 3 * d), (-3 * d, -3 * d), (3 * d, -3 * d)]);
    // negative case: the last edge is too short to reach (3,-3)
    let f = [e[0], e[1], e[2], ((4, -3), (9, -3))];
    assert!(square_on(&f).is_none());
    // singular case: with four sides of the square [-3,3]^2 there are infinitely many squares
    assert!(square_on(&[((3, 1), (3, 7)), e[1], e[2], e[3]]).is_none());
    assert!(simple(&[(0, 0), (4, 0), (4, 4), (1, 4)]));
    assert!(!simple(&[(0, 0), (4, 0), (4, 4), (1, -1)]));
    println!("validation: known square found, short edge rejected, simple and non-simple path told apart: OK");
}

// ---- the arm: r^2 * theta stays between 1 and 9/8, theta in turns ----
fn arm(s: f64) -> (f64, f64) {
    let l = s.ln();
    let theta = s * (1.0 + 0.026 * (62.0 * l + 1.6 * (7.0 * l).sin()).sin());
    let phase = theta - theta.floor();
    let tau = std::f64::consts::TAU;
    let w = 0.45 * (tau * 3.0 * phase + 2.0 * l).sin() + 0.35 * (tau * 7.0 * phase - 3.0 * l).sin() + 0.2 * (tau * 17.0 * phase).cos();
    let rho = 1.0625 / s * (1.0 + 0.021 * w);
    (theta, rho)
}
struct Arm { v: Vec<P>, th: Vec<f64> }
fn build(s0: f64, s1: f64, per: f64) -> Arm {
    let (mut v, mut th) = (vec![], vec![]);
    let mut s = s0;
    let (mut lo, mut hi, mut back) = (9.0f64, 0.0f64, 0.0f64);
    let mut mx = 0.0f64;
    while s <= s1 {
        let (t, rho) = arm(s);
        lo = lo.min(rho * t); hi = hi.max(rho * t);
        mx = mx.max(t); back = back.max(mx - t);
        let a = std::f64::consts::TAU * t;
        v.push(((U * rho.sqrt() * a.cos()).round() as i64, (U * rho.sqrt() * a.sin()).round() as i64));
        th.push(t);
        // the step in s: theta changes by at most 1/per, and s by at most 1.5/per
        let mut d = 1.5 / per;
        while (0..=12).any(|i| (arm(s + d * i as f64 / 12.0).0 - t).abs() > 1.0 / per) { d *= 0.9; }
        s += d;
    }
    println!("arm: {} vertices, r^2*theta at the vertices in [{:.4},{:.4}] (floating point), turns back by up to {:.2} turns", v.len(), lo, hi, back);
    Arm { v, th }
}
fn at(a: &Arm, u: f64) -> (f64, f64) {
    let n = a.v.len() - 1;
    let u = u.max(0.0).min(n as f64 - 1e-9);
    let i = u as usize; let f = u - i as f64;
    let (p, q) = (a.v[i], a.v[i + 1]);
    ((p.0 as f64 * (1.0 - f) + q.0 as f64 * f) / U, (p.1 as f64 * (1.0 - f) + q.1 as f64 * f) / U)
}
/// defect: z1 = m + i d, z3 = m - i d where m, d come from z0, z2
fn defect(a: &Arm, u: &[f64; 4]) -> [f64; 4] {
    let z: Vec<(f64, f64)> = u.iter().map(|&x| at(a, x)).collect();
    let (mx, my) = ((z[0].0 + z[2].0) / 2.0, (z[0].1 + z[2].1) / 2.0);
    let (dx, dy) = ((z[0].0 - z[2].0) / 2.0, (z[0].1 - z[2].1) / 2.0);
    [z[1].0 - mx + dy, z[1].1 - my - dx, z[3].0 - mx - dy, z[3].1 - my + dx]
}
fn newton(a: &Arm, mut u: [f64; 4]) -> Option<[f64; 4]> {
    for _ in 0..60 {
        let f = defect(a, &u);
        let nrm: f64 = f.iter().map(|x| x * x).sum();
        if nrm < 1e-22 { return Some(u); }
        let mut j = [[0.0f64; 5]; 4];
        for c in 0..4 {
            let mut w = u; w[c] += 1e-4;
            let g = defect(a, &w);
            for r in 0..4 { j[r][c] = (g[r] - f[r]) / 1e-4; }
        }
        for r in 0..4 { j[r][4] = -f[r]; }
        for c in 0..4 {
            let mut p = c;
            for r in c..4 { if j[r][c].abs() > j[p][c].abs() { p = r; } }
            if j[p][c].abs() < 1e-14 { return None; }
            j.swap(p, c);
            for r in 0..4 { if r != c { let m = j[r][c] / j[c][c]; for q in c..5 { j[r][q] -= m * j[c][q]; } } }
        }
        for c in 0..4 { let st = (j[c][4] / j[c][c]).max(-4.0).min(4.0); u[c] += st; }
        if u.iter().any(|&x| x < 0.0 || x > a.v.len() as f64 - 1.0) { return None; }
    }
    None
}
fn index_of(a: &Arm, t: f64) -> f64 { a.th.iter().position(|&x| x >= t).unwrap() as f64 }
struct Sq { z: [(f64, f64); 4], th: [f64; 4] }
fn find(a: &Arm, want: [f64; 4], spread: f64, seed: &mut u64) -> Vec<Sq> {
    let mut out: Vec<Sq> = vec![];
    let mut keys: Vec<[usize; 4]> = vec![];
    for _ in 0..4000 {
        let mut u = [0.0; 4];
        for k in 0..4 {
            *seed ^= *seed << 13; *seed ^= *seed >> 7; *seed ^= *seed << 17;
            let r = (*seed % 1_000_003) as f64 / 1_000_003.0 - 0.5;
            u[k] = index_of(a, want[k] + r * spread);
        }
        if let Some(w) = newton(a, u) {
            let i = [w[0] as usize, w[1] as usize, w[2] as usize, w[3] as usize];
            if keys.contains(&i) { continue; }
            let e = [(a.v[i[0]], a.v[i[0] + 1]), (a.v[i[1]], a.v[i[1] + 1]), (a.v[i[2]], a.v[i[2] + 1]), (a.v[i[3]], a.v[i[3] + 1])];
            if let Some((z, d)) = square_on(&e) {
                keys.push(i);
                let q: Vec<(f64, f64)> = z.iter().map(|&(x, y)| (x as f64 / d as f64 / U, y as f64 / d as f64 / U)).collect();
                let mut th = [0.0; 4];
                for k in 0..4 { let f = w[k] - i[k] as f64; th[k] = a.th[i[k]] * (1.0 - f) + a.th[i[k] + 1] * f; }
                out.push(Sq { z: [q[0], q[1], q[2], q[3]], th });
            }
        }
    }
    out
}
fn main() {
    validate();
    let dir = std::env::args().nth(1).unwrap_or(".".into());
    let a = build(1.62, 34.0, 44.0);
    assert!(simple(&a.v), "the polygon is not simple");
    println!("the polygon is simple: exact test of all pairs of edges OK");
    band::certify(&a.v.iter().map(|p| (p.0 as i128, p.1 as i128)).collect::<Vec<_>>(), 1);
    let mut seed = 88172645463325252u64;
    let mut s1 = find(&a, [2.6, 4.0, 7.5, 4.0], 2.2, &mut seed);
    let mut s2 = find(&a, [13.5, 18.0, 26.0, 18.0], 7.0, &mut seed);
    let info = |s: &Sq| { let x: Vec<f64> = s.z.iter().map(|z| z.0 * z.0 + z.1 * z.1).collect(); (x[0], x[1], x[2], x[3]) };
    for (n, l) in [("first", &s1), ("second", &s2)] {
        println!("{} place: {} squares certified", n, l.len());
    }
    let pick = |l: &mut Vec<Sq>, lo: f64, hi: f64, top: f64| -> Sq {
        // the vertex z0 farthest out among those with x0/x2 in [lo,hi]
        let mut best = 0; let mut b = -1.0;
        for (i, s) in l.iter().enumerate() { let x = info(s); let q = x.0 / x.2; let dot = |j: usize| s.z[j].0 * s.z[j + 2].0 + s.z[j].1 * s.z[j + 2].1; if dot(0) < 0.0 && dot(1) < 0.0 && x.0 < top && q >= lo && q <= hi && q > b { b = q; best = i; } }
        l.swap_remove(best)
    };
    let q1 = pick(&mut s1, 1.5, 3.4, 1.0);
    let q2 = pick(&mut s2, 1.5, 3.4, 0.084);
    println!("chosen: turns {:?} and {:?}", q1.th, q2.th);
    for q in [&q1, &q2] { let x = info(q); println!("  r^2: {:.5} {:.5} {:.5} {:.5}", x.0, x.1, x.2, x.3); }
    let col = "sqC";
    // ---- figure 1: two panels ----
    let (sc, rad) = (4.3, 0.30);        // left panel scale; radius of the magnified disc
    let mag = 2.7 / rad;                // right panel
    let mut t = String::new();
    let cut = a.th.iter().position(|&x| x > 1.0625 / (rad * rad) * 0.93).unwrap();
    let path = |f: &dyn Fn(P) -> (f64, f64), r: std::ops::Range<usize>| -> String {
        let mut s = String::new();
        for (n, i) in r.enumerate() { let q = f(a.v[i]); if n > 0 { s.push_str(if n % 9 == 0 { "\n--" } else { "--" }); } write!(s, "({:.3},{:.3})", q.0, q.1).unwrap(); }
        s
    };
    let square = |s: &Sq, f: f64| -> String {
        let p: Vec<String> = s.z.iter().map(|z| format!("({:.4},{:.4})", z.0 * f, z.1 * f)).collect();
        let mut o = format!("\\filldraw[{},fill opacity=.10,line width=1.1pt,line join=round] {}--{}--{}--{}--cycle;\n", col, p[0], p[1], p[2], p[3]);
        for (k, z) in s.z.iter().enumerate() {
            let r = (z.0 * z.0 + z.1 * z.1).sqrt();
            let e = 0.30 / f;
            write!(o, "\\fill[{}] {} circle (1.9pt); \\node[{},fill=white,fill opacity=.8,text opacity=1,inner sep=.8pt] at ({:.3},{:.3}) {{\\small $z_{}$}};\n", col, p[k], col, z.0 * f * (1.0 + e / r), z.1 * f * (1.0 + e / r), k).unwrap();
        }
        o
    };
    writeln!(t, "\\begin{{scope}}\n\\clip (0,0) circle (3.62);\n\\draw[line width=.6pt] {};", path(&|p| (p.0 as f64 / U * sc, p.1 as f64 / U * sc), 0..cut + 60)).unwrap();
    writeln!(t, "\\end{{scope}}\n\\filldraw[fill=discC!13,draw=discC] (0,0) circle ({:.3});\n\\fill (0,0) circle (1.2pt) node[below] {{\\small $p$}};", rad * sc).unwrap();
    t.push_str(&square(&q1, sc));
    let i0 = (0..a.v.len()).find(|&i| { let p = a.v[i]; ((p.0 as f64).powi(2) + (p.1 as f64).powi(2)).sqrt() < 1.05 * rad * U }).unwrap();
    writeln!(t, "\\begin{{scope}}[xshift=6.9cm]\n\\fill[discC!13] (0,0) circle (2.7);\n\\begin{{scope}}\n\\clip (0,0) circle (2.7);\n\\draw[line width=.3pt] {};\n\\end{{scope}}", path(&|p| (p.0 as f64 / U * mag, p.1 as f64 / U * mag), i0..a.v.len())).unwrap();
    writeln!(t, "\\draw[discC] (0,0) circle (2.7);\n\\fill (0,0) circle (1.2pt) node[below] {{\\small $p$}};").unwrap();
    t.push_str(&square(&q2, mag));
    writeln!(t, "\\end{{scope}}\n\\draw[discC,densely dashed] ({:.3},{:.3})--(6.9,2.7) ({:.3},{:.3})--(6.9,-2.7);", 0.0, rad * sc, 0.0, -rad * sc).unwrap();
    fs::write(format!("{}/fig_arm.tex", dir), &t).unwrap();
    println!("right panel magnifies by {:.2}", mag / sc);
    // ---- figure 2: argument against squared distance ----
    let (hx, hy) = (1.42, 8.3);
    let end = 9.6;
    let mut t = String::new();
    let band = |k: f64, rev: bool| -> String { let n = 80; let mut v: Vec<String> = (0..=n).map(|i| { let th = 1.62 + (end - 1.62) * i as f64 / n as f64; format!("({:.3},{:.3})", hx * th, hy * k / th) }).collect(); if rev { v.reverse(); } v.join("--") };
    writeln!(t, "\\fill[discC!13] {}--{}--cycle;\n\\draw[discC] {};\n\\draw[discC] {};", band(1.0, false), band(1.125, true), band(1.0, false), band(1.125, false)).unwrap();
    let mut s = String::new();
    let mut n = 0;
    // the edges are drawn as they are: along an edge the argument and r^2 are computed at 4 points
    'o: for i in 0..a.v.len() - 1 {
        for j in 0..4 {
            let f = j as f64 / 4.0;
            let (x, y) = ((a.v[i].0 as f64 * (1.0 - f) + a.v[i + 1].0 as f64 * f) / U, (a.v[i].1 as f64 * (1.0 - f) + a.v[i + 1].1 as f64 * f) / U);
            let mut th = y.atan2(x) / std::f64::consts::TAU;
            th += (a.th[i] * (1.0 - f) + a.th[i + 1] * f - th).round();
            if th > end { break 'o; }
            if n > 0 { s.push_str(if n % 9 == 0 { "\n--" } else { "--" }); }
            write!(s, "({:.3},{:.3})", hx * th, hy * (x * x + y * y)).unwrap(); n += 1;
        }
    }
    writeln!(t, "\\draw[line width=.6pt,line join=round] {};", s).unwrap();
    let base = 0.35;
    writeln!(t, "\\draw[->] ({:.3},{:.3})--({:.3},{:.3}) node[below left,yshift=-9pt] {{\\small argument (turns)}};\n\\draw[->] ({:.3},{:.3})--({:.3},{:.3}) node[left] {{\\small $|z-p|^2$}};", hx * 1.45, base, hx * end + 0.35, base, hx * 1.45, base, hx * 1.45, hy * 0.70).unwrap();
    for k in 0..4 {
        let x = q1.z[k].0.powi(2) + q1.z[k].1.powi(2);
        let (px, py) = (hx * q1.th[k], hy * x);
        writeln!(t, "\\draw[sqC,thin,densely dashed] ({:.3},{:.3})--({:.3},{:.3})--({:.3},{:.3});\n\\fill[sqC] ({:.3},{:.3}) circle (2pt);\n\\node[sqC,below] at ({:.3},{:.3}) {{\\small $z_{}$}};\n\\node[sqC,left] at ({:.3},{:.3}) {{\\small $x_{}$}};",
            hx * 1.45, py, px, py, px, base, px, py, px, base, k, hx * 1.45, py, k).unwrap();
    }
    fs::write(format!("{}/fig_lift.tex", dir), &t).unwrap();
    // ---- README figure: the left panel ----
    let mut g = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\"><rect width=\"472\" height=\"412\" fill=\"#fff\"/>\n");
    let (ox, oy, f) = (236.0, 206.0, 250.0);
    let pts: Vec<String> = a.v.iter().map(|p| format!("{:.1},{:.1}", ox + f * p.0 as f64 / U, oy - f * p.1 as f64 / U)).collect();
    writeln!(g, "<polyline fill=\"none\" stroke=\"#000\" stroke-width=\"1\" stroke-linejoin=\"round\" points=\"{}\"/>", pts.join(" ")).unwrap();
    for q in [&q1, &q2] {
        let c: Vec<String> = q.z.iter().map(|z| format!("{:.2},{:.2}", ox + f * z.0, oy - f * z.1)).collect();
        writeln!(g, "<polygon points=\"{}\" fill=\"#D1342F\" fill-opacity=\"0.10\" stroke=\"#D1342F\" stroke-width=\"2\"/>", c.join(" ")).unwrap();
        for p in &c { let (x, y) = p.split_once(',').unwrap(); writeln!(g, "<circle cx=\"{}\" cy=\"{}\" r=\"3.2\" fill=\"#D1342F\"/>", x, y).unwrap(); }
    }
    writeln!(g, "<circle cx=\"{}\" cy=\"{}\" r=\"2.4\"/></svg>", ox, oy).unwrap();
    fs::write(format!("{}/readme-figure.svg", dir), g).unwrap();
    nested(&dir);
}
// ---- figure 3: a sketch of the nested spirals (slower law and larger copies than in the proof) ----
/// one spiral: from |z| = l almost straight to the unit circle, then `turns` turns; r^2 = 1 + 1 - 0.28 t/(2 pi) for t >= 0
fn strand(turns: f64, l: f64) -> Vec<(f64, f64)> {
    let tau = std::f64::consts::TAU;
    let mut v = vec![];
    // outer part, computed from t = 0 backwards: d(r^2)/dt = -(0.28/tau + 14 u^1.5 r^2), u = -t
    let (mut u, mut x, du) = (0.0f64, 2.0f64, 5e-4f64);
    let mut out = vec![];
    let mut k = 0;
    while x < l * l { x += du * (0.28 / tau + 14.0 * u.powf(1.5) * x); u += du; k += 1; if k % 12 == 0 { out.push((x.sqrt() * u.cos(), -x.sqrt() * u.sin())); } }
    out.reverse(); v.extend(out);
    let n = (turns * 72.0) as usize;
    for i in 0..=n { let t = tau * i as f64 / 72.0; let r = (2.0 - 0.28 * t / tau).sqrt(); v.push((r * t.cos(), r * t.sin())); }
    v
}
fn nested(dir: &str) {
    let l = 5.0;
    let e = strand(3.0, l);
    let ratio = 0.019; // next radius : this radius
    // S = segment + copy of e, whose end is replaced by a smaller copy, and so on; three levels
    let mut path: Vec<(f64, f64)> = vec![(e[0].0 + 6.0 * (e[0].0 - e[1].0), e[0].1 + 6.0 * (e[0].1 - e[1].1))];
    let (mut q, mut w) = ((0.0f64, 0.0f64), (1.0f64, 0.0f64));
    let mut centres = vec![q];
    for level in 0..3 {
        let map = |z: (f64, f64)| (q.0 + z.0 * w.0 - z.1 * w.1, q.1 + z.0 * w.1 + z.1 * w.0);
        let r = w.0.hypot(w.1);
        let end = map(*e.last().unwrap());
        let rn = r * ratio;
        let mut keep: Vec<(f64, f64)> = vec![];
        for &z in &e { let m = map(z); if level < 2 && (m.0 - end.0).hypot(m.1 - end.1) < l * rn { break; } keep.push(m); }
        if level < 2 {
            let a = *keep.last().unwrap();
            let d = ((a.0 - end.0), (a.1 - end.1));
            let e0 = e[0]; let n = e0.0 * e0.0 + e0.1 * e0.1;
            w = ((d.0 * e0.0 + d.1 * e0.1) / n, (d.1 * e0.0 - d.0 * e0.1) / n); // w * e0 = d
        }
        path.extend(keep);
        q = end; centres.push(q);
    }
    let q2 = centres[1];
    let pr = |w: &[(f64, f64)], f: &dyn Fn((f64, f64)) -> (f64, f64)| -> String {
        let mut s = String::new(); let mut n = 0; let mut last = (9e9f64, 9e9f64);
        for (i, &z) in w.iter().enumerate() { let q = f(z); if (q.0 - last.0).hypot(q.1 - last.1) < 0.025 && i + 1 < w.len() { continue; } last = q; if n > 0 { s.push_str(if n % 9 == 0 { "\n--" } else { "--" }); } write!(s, "({:.3},{:.3})", q.0, q.1).unwrap(); n += 1; }
        s
    };
    let mut t = String::new();
    let sc = 1.2;
    let hole = l * ratio * 1.12;
    writeln!(t, "\\draw[line width=.6pt] {};", pr(&path, &|z| (z.0 * sc, z.1 * sc))).unwrap();
    writeln!(t, "\\draw[discC] ({:.3},{:.3}) circle ({:.3});", q2.0 * sc, q2.1 * sc, hole * sc).unwrap();
    writeln!(t, "\\node at (0,0) {{\\small $q_1$}};").unwrap();
    let f2 = 2.0 / hole;
    writeln!(t, "\\begin{{scope}}[xshift=9.4cm]\n\\fill[discC!13] (0,0) circle (2);\n\\clip (0,0) circle (2);").unwrap();
    let near = |z: (f64, f64)| (z.0 - q2.0).hypot(z.1 - q2.1) < hole * 1.3;
    let mut cur: Vec<(f64, f64)> = vec![];
    let mut runs = vec![];
    for &z in &path { if near(z) { cur.push(z); } else if cur.len() > 1 { runs.push(std::mem::take(&mut cur)); } else { cur.clear(); } }
    if cur.len() > 1 { runs.push(cur); }
    for r in &runs { writeln!(t, "\\draw[line width=.6pt] {};", pr(r, &|z| ((z.0 - q2.0) * f2, (z.1 - q2.1) * f2))).unwrap(); }
    let q3 = centres[2];
    writeln!(t, "\\draw[discC,line width=1pt] (0,0) circle (2);\n\\node at (0,0) {{\\small $q_2$}};\n\\end{{scope}}").unwrap();
    writeln!(t, "\\node[anchor=west] at ({:.3},{:.3}) {{\\small $q_3$}};", 9.4 + (q3.0 - q2.0) * f2 + 0.42, (q3.1 - q2.1) * f2 - 0.16).unwrap();
    writeln!(t, "\\draw[discC,densely dashed] ({:.3},{:.3})--(9.4,2) ({:.3},{:.3})--(9.4,-2);", q2.0 * sc, q2.1 * sc + hole * sc, q2.0 * sc, q2.1 * sc - hole * sc).unwrap();
    fs::write(format!("{}/fig_nested.tex", dir), &t).unwrap();
}
/// Exact check of 1 <= theta*r^2 <= 9/8 on every edge of an integer polygon.
mod band {
    type P = (i128, i128);
    const S: i128 = 100_000_000_000_000_000; // fixed point: 1 is 1e17 units
    const ERR: i128 = 1000; // error bound of atan_small in these units (30 terms, each with an error below 5 units; tail below 1 unit)
    const SUB: i128 = 16; // pieces per edge
    const U: i128 = 100_000; // the coordinates have the unit 1e-5

    /// atan(a/S) for |a| <= S/2 + 1, with an error below ERR
    fn atan_small(a: i128) -> i128 {
        assert!(a.abs() <= S / 2 + 1);
        let s2 = a * a / S;
        let (mut p, mut sum) = (a, 0i128);
        for k in 0..30i128 {
            let t = p / (2 * k + 1);
            if k % 2 == 0 { sum += t } else { sum -= t }
            p = p * s2 / S;
        }
        sum
    }
    /// enclosure of atan(n/d), 0 <= n <= d, by atan t = atan 1/2 + atan((2t-1)/(2+t)); the argument is rounded down and up
    fn atan01(n: i128, d: i128) -> (i128, i128) {
        let lo = ((2 * n - d) * S).div_euclid(2 * d + n);
        let h = atan_small(S / 2);
        (h + atan_small(lo) - 2 * ERR, h + atan_small(lo + 1) + 2 * ERR)
    }
    /// enclosure of 2*pi by Machin's formula
    fn two_pi() -> (i128, i128) {
        let v = 32 * atan_small(S / 5) - 8 * atan_small(S / 239);
        (v - 60 * ERR, v + 60 * ERR)
    }
    /// enclosure of the argument of p in turns, in [0,1)
    fn turn(p: P, tp: (i128, i128)) -> (i128, i128) {
        let (x, y) = p;
        assert!(x != 0 || y != 0);
        let (ax, ay) = (x.abs(), y.abs());
        // the angle of (|x|,|y|), between 0 and 1/4
        let q = |iv: (i128, i128)| (iv.0.max(0) * S / tp.1 - 1, iv.1 * S / tp.0 + 1);
        let phi = if ay <= ax { q(atan01(ay, ax)) } else { let w = q(atan01(ax, ay)); (S / 4 - w.1, S / 4 - w.0) };
        if y >= 0 {
            if x >= 0 { phi } else { (S / 2 - phi.1, S / 2 - phi.0) }
        } else if x < 0 { (S / 2 + phi.0, S / 2 + phi.1) } else { (S - phi.1, S - phi.0) }
    }
    /// change of the integer part of the argument along the segment from p to q, which must not contain 0
    fn step(p: P, q: P) -> i128 {
        let c = p.0 * q.1 - p.1 * q.0;
        if c == 0 { assert!(p.0 * q.0 + p.1 * q.1 > 0, "segment through 0"); return 0; }
        // the segment crosses the positive x-axis: y changes between < 0 and >= 0, and x > 0 at the crossing
        if p.1 < 0 && q.1 >= 0 && c > 0 { 1 } else if p.1 >= 0 && q.1 < 0 && c < 0 { -1 } else { 0 }
    }
    #[derive(PartialEq, Debug)]
    enum V { Yes, No, Undecided }
    /// Is lo <= theta*r^2 <= hi on the polygon (lo, hi fractions; k0 = integer part of the argument at the first vertex)?
    /// Also returns certified bounds of theta*r^2 in units 1e-6, and the integer part of the argument at the last vertex.
    fn band(v: &[P], k0: i128, lo: P, hi: P) -> (V, i128, i128, i128) {
        let tp = two_pi();
        let den = SUB * SUB * U * U; // r^2 = integer/den
        let one = den * 1_000_000_000_000;
        let (mut k, mut res, mut mn, mut mx) = (k0, V::Yes, i128::MAX, 0i128);
        let mut cur = (v[0].0 * SUB, v[0].1 * SUB);
        let mut th = turn(cur, tp);
        for e in v.windows(2) {
            let (dx, dy) = (e[1].0 - e[0].0, e[1].1 - e[0].1);
            for j in 1..=SUB {
                let nx = (e[0].0 * SUB + j * dx, e[0].1 * SUB + j * dy);
                let (r0, r1) = (cur.0 * cur.0 + cur.1 * cur.1, nx.0 * nx.0 + nx.1 * nx.1);
                let k1 = k + step(cur, nx);
                let t1 = turn(nx, tp);
                // on the piece the argument is monotone, and r^2 is a convex quadratic function with leading coefficient |piece|^2
                let (tl, tu) = ((k * S + th.0).min(k1 * S + t1.0), (k * S + th.1).max(k1 * S + t1.1));
                let (rmin, rmax) = (r0.min(r1) - (dx * dx + dy * dy + 3) / 4, r0.max(r1));
                assert!(rmin > 0 && tl > 0);
                // theta in units 1e-12, rounded outwards
                let (a, b) = (tl / 100_000, tu / 100_000 + 1);
                mn = mn.min(a * rmin / (den * 1_000_000));
                mx = mx.max(b * rmax / (den * 1_000_000) + 1);
                // certain violation at the end of the piece
                let (ea, eb) = ((k1 * S + t1.0) / 100_000 * r1, ((k1 * S + t1.1) / 100_000 + 1) * r1);
                if eb * lo.1 < lo.0 * one || ea * hi.1 > hi.0 * one { return (V::No, mn, mx, k1); }
                if a * rmin * lo.1 < lo.0 * one || b * rmax * hi.1 > hi.0 * one { res = V::Undecided; }
                cur = nx; k = k1; th = t1;
            }
        }
        (res, mn, mx, k)
    }
    fn validate(v: &[P], k0: i128) {
        let tp = two_pi();
        // 2 pi = 6.28318530717958647692...
        assert!(tp.0 <= 628318530717958647 && tp.1 >= 628318530717958648 && tp.1 - tp.0 < 200_000);
        for (p, n) in [((1, 0), 0), ((1, 1), 1), ((0, 1), 2), ((-1, 1), 3), ((-1, 0), 4), ((-1, -1), 5), ((0, -1), 6), ((1, -1), 7)] {
            let t = turn(p, tp);
            assert!(t.0 <= n * S / 8 && n * S / 8 <= t.1 && t.1 - t.0 < 10_000);
        }
        // atan(3/4) + atan(4/3) is a quarter of a turn
        let (a, b) = (turn((4, 3), tp), turn((3, 4), tp));
        assert!(a.0 + b.0 <= S / 4 && S / 4 <= a.1 + b.1);
        // a square path around 0 makes one turn, the reversed path minus one turn
        let sq: [P; 5] = [(1, -1), (1, 1), (-1, 1), (-1, -1), (1, -1)];
        assert_eq!(sq.windows(2).map(|e| step(e[0], e[1])).sum::<i128>(), 1);
        assert_eq!(sq.windows(2).map(|e| step(e[1], e[0])).sum::<i128>(), -1);
        // negative cases: for this polygon narrower bands are false, and so is the right band with a wrong number of turns
        assert_eq!(band(v, k0, (103, 100), (9, 8)).0, V::No);
        assert_eq!(band(v, k0, (1, 1), (109, 100)).0, V::No);
        assert_eq!(band(v, k0 + 1, (1, 1), (9, 8)).0, V::No);
        println!("validation of the band test: 2 pi, eighths of a turn, turns of a square path, three false bands rejected: OK");
    }
    pub fn certify(v: &[P], k0: i128) {
        validate(v, k0);
        let (r, a, b, k) = band(v, k0, (1, 1), (9, 8));
        assert_eq!(r, V::Yes);
        println!("1 <= r^2*theta <= 9/8 on all edges: exact test OK; r^2*theta lies in [{:.6},{:.6}]", a as f64 / 1e6, b as f64 / 1e6);
        let tp = two_pi();
        println!("argument of the first vertex {:.3}, of the last vertex {:.3} turns", k0 as f64 + turn(v[0], tp).0 as f64 / S as f64, k as f64 + turn(v[v.len() - 1], tp).0 as f64 / S as f64);
    }
}
