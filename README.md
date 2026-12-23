# Odd-gap orientations in Gale’s Nim

This Lean project proves two structural results about the losing positions of
four-heap Gale’s Nim. A move reduces one heap whenever at least two heaps are
nonempty. Fixing two positive heaps `a < b` gives a row that sends each third
heap `x` to the fourth heap making the position losing.

- **Eventual orientation.** Suppose the row eventually pairs every address
  forward or backward by the same odd gap `d`, and the forward direction is
  used at parity `p`. Then `(d / 2 + p) % 2` is 1 precisely when `b` is obtained
  from `a` by toggling its least significant bit.
- **A longer crossing edge.** Suppose an even mature cut `c` begins a width-`d`
  segment with this alternating pattern and the corresponding parity is wrong.
  Then some endpoint `y` in `[c + d, c + a + b)` has its partner below `c`.
  This edge crosses the same cut and has length strictly greater than `d`.

`Challenge.lean` defines the game and states both results. `Solution.lean`
exports the proofs from `math/`. Comparator also verifies existence of a losing
completion and the decrease of the heap sum used to define the game by recursion.
The paper introduces the underlying symmetric mex and reservation-window
framework. [R4855-RC2 paper and source supplement](https://doi.org/10.5281/zenodo.25555710) · [Paper version binding](paper-release.json)

## Replay

Use a Linux environment with bubblewrap, Python 3, and the toolchain in
`lean-toolchain`. The Lake manifest pins Mathlib and all transitive packages.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The official full Palomar workflow also runs independent proof kernels. The
source licence is MIT.
