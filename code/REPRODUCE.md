# How to repeat the computations

The programs compute with integers and rational numbers, or with intervals: every number is replaced by an interval that contains it, and
every operation is rounded outwards. No theorem depends on a line of output that says "floating point". You need Rust (edition 2024,
version 1.85 or later). Run all commands in this directory, `code/`, so that
the paths `results/...` are found. Build once:

    cargo build --release --manifest-path rust/Cargo.toml

The times below were measured on one core of a desktop computer. The time lines in the output differ from run to run; every other line
must be the same. For the formal proofs see [`lean/README.md`](lean/README.md).

## Inscribed squares can be small

**The computation behind Theorem 3 (a)** (Appendix C.1 of the paper). No other theorem of that paper needs a computation.

    rust/target/release/ringnice exact results/ringnice/final_B.spec

Time: about 2 seconds. Expected output: [`results/ringnice/final_B.certificate.txt`](results/ringnice/final_B.certificate.txt). The lines to look at are

    cells examined 9032
    closed by SIDE 379, by DISTANCE 4035, by the LEMMA 152
    ok    cells left open: 0
    PROVED: for every R with 1 + sqrt2 < R <= 483/200, ...

**The tests of the program**, among them two cases in which it must fail.

    rust/target/release/ringnice validate

Time: about 10 minutes. Expected output: [`results/ringnice/validation.txt`](results/ringnice/validation.txt); each of the six
validations ends with `PASSED`. The last two lines of the stored file, `total time` and `exit`, come from the shell, not from the program.

**Input data.** `results/ringnice/final_B.spec` describes the curve. `results/ringnice/nice9.spec` is a second curve, used in the
tests. `results/tvcells/records/n214_i8.txt` lists the 100 lattice points of the grid curve of Proposition 25, which is checked in Lean.

**The figures.** The program computes the coordinates in the figures and prints them.

    rustc -O -C debug-assertions=on -o figures ../papers/small/figures.rs
    ./figures results/tvcells/records/n214_i8.txt OUTPUT_DIRECTORY
