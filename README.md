# Bruck–Ryser–Chowla theorem

Let `B` be a `(v, b, r, k, λ)`-design (a 2-design) on `v` points: a family of `b` blocks (repetition allowed), each with `k` points, with `k, r, λ ≥ 1`, `v > k`, every point in `r` blocks and every pair of distinct points in `λ` blocks. If `v = b`, then: if `v` is even, `k - λ` is the square of an integer; if `v` is odd, the equation `x² - (k - λ)y² - (-1)^((v-1)/2) λ z² = 0` has an integer solution `(x, y, z)` with not all of `x, y, z` zero. The converse and the projective-plane corollary are not part of this statement.

**Source:** Wikipedia, "Bruck–Ryser–Chowla theorem"; R. H. Bruck and H. J. Ryser, *Canad. J. Math.* 1 (1949) 88–93; S. Chowla and H. J. Ryser, *Canad. J. Math.* 2 (1950) 93–99.
**Status:** verified, Tier 3.

## What is checked

`Theorems/BruckRyserChowla/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

This is the classical Chowla–Ryser argument, with no Hasse–Minkowski theorem. The incidence matrix `N` over ℚ satisfies `N Nᵀ = (k-λ)I + λJ`, so `(det N)² = (k-λ)^(v-1) k²`, which gives the even case. For odd `v`, Lagrange's four-square theorem gives a block-diagonal rational map `Q` with `|Qy|² = (k-λ)|y|²`. A sign-by-sign elimination lemma (by induction, without determinants) then finds a rational point with `xᵢ = ±uᵢ`, leaving `x² = (k-λ)y² ± λz²` over ℚ, and denominators are cleared. The cases `v ≡ 1` and `v ≡ 3 (mod 4)` are handled separately (the latter pads one variable). Everything is indexed by ℕ to avoid `Fin` arithmetic; the shared linear algebra is in `Core.lean`.

Main Mathlib lemmas: `Nat.sum_four_squares`, `Matrix.det_one_add_mul_comm`, `Matrix.mul_nonsing_inv`, `Matrix.det_mul`, `Rat.isSquare_intCast_iff`, `Finset.sum_range_succ`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
