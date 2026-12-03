import Mathlib

/-!
# Bruck–Ryser–Chowla theorem — statement B (Gauss, Formalizer B)

Elementary phrasing: a design is given by its 0/1 incidence table
`inc : Fin v → Fin b → Bool` (`inc x j = true` means point `x` lies in block `j`).
Block `j` is the subset `{x | inc x j}` of the point set `Fin v`; blocks are indexed
by `Fin b`, so repeated blocks are allowed (a *family* of subsets). Every count is a
plain `Finset.card` of a `filter` over `Finset.univ`.

Mapping of the source quote to the Lean (one line each):
* "a finite set X (of elements called points)"          → points are `Fin v`, so `v = |X|`.
* "a family of … subsets of X, called blocks"            → `inc : Fin v → Fin b → Bool`, block `j` = `{x | inc x j = true}`; `b` = number of blocks.
* "k-element subsets"                                    → `hk : ∀ j, (univ.filter (inc · j)).card = k`.
* "any x in X is contained in r blocks"                  → `hr : ∀ x, (univ.filter (inc x ·)).card = r`.
* "any pair of distinct points x and y … in λ blocks"    → `hlam : ∀ x y, x ≠ y → (univ.filter (fun j => inc x j && inc y j)).card = lam`.
* "integers k, r, λ ≥ 1"                                 → `1 ≤ k`, `1 ≤ r`, `1 ≤ lam` (all in `ℕ`; `λ` is a Lean keyword, so `lam`).
* "it is also assumed that v > k"                        → `k < v`.
* "a (v, b, r, k, λ)-design exists with v = b"           → `v = b`, and the theorem is quantified over all such data.
* "(implying k = r and λ(v − 1) = k(k − 1))"             → consequences, not hypotheses; not assumed.
* "if v is even, then k − λ is a square"                 → `Even v → ∃ m : ℤ, (k : ℤ) - lam = m ^ 2`.
* "if v is odd, … has a nontrivial solution"             → `Odd v → ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ …`.
* "x² − (k − λ)y² − (−1)^((v−1)/2) λ z² = 0"             → `x^2 - ((k:ℤ) - lam) * y^2 - (-1)^((v-1)/2) * lam * z^2 = 0`
                                                            (`(v-1)/2` is ℕ division, exact since `v` is odd).
-/

namespace TuriMath.BruckRyserChowla.B

open Finset

/-- The incidence table `inc` is a `(v, b, r, k, λ)`-design (2-design / BIBD) in the
quoted sense, with points `Fin v` and blocks indexed by `Fin b`. -/
def IsDesign (v b r k lam : ℕ) (inc : Fin v → Fin b → Bool) : Prop :=
  1 ≤ k ∧ 1 ≤ r ∧ 1 ≤ lam ∧ k < v ∧
  (∀ j : Fin b, (univ.filter (fun x : Fin v => inc x j = true)).card = k) ∧
  (∀ x : Fin v, (univ.filter (fun j : Fin b => inc x j = true)).card = r) ∧
  (∀ x y : Fin v, x ≠ y →
    (univ.filter (fun j : Fin b => inc x j = true ∧ inc y j = true)).card = lam)

/-- **Bruck–Ryser–Chowla.** If a `(v, b, r, k, λ)`-design exists with `v = b`, then
for even `v`, `k - λ` is the square of an integer, and for odd `v`,
`x² - (k-λ) y² - (-1)^((v-1)/2) λ z² = 0` has an integer solution other than `(0,0,0)`. -/
def Statement : Prop :=
  ∀ (v b r k lam : ℕ) (inc : Fin v → Fin b → Bool),
    IsDesign v b r k lam inc → v = b →
      (Even v → ∃ m : ℤ, (k : ℤ) - lam = m ^ 2) ∧
      (Odd v → ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        x ^ 2 - ((k : ℤ) - lam) * y ^ 2 - (-1 : ℤ) ^ ((v - 1) / 2) * lam * z ^ 2 = 0)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The Fano plane: points and lines `Fin 7`, line `j` = `{j, j+1, j+3}`. -/
def fano : Fin 7 → Fin 7 → Bool := fun x j => decide (x - j = 0 ∨ x - j = 1 ∨ x - j = 3)

/-- The Fano plane is a symmetric `(7, 7, 3, 3, 1)`-design (odd case). -/
example : IsDesign 7 7 3 3 1 fano := by
  unfold IsDesign fano; decide

/-- All 3-subsets of a 4-set (block `j` = everything except point `j`):
a symmetric `(4, 4, 3, 3, 2)`-design (even case). -/
def compl4 : Fin 4 → Fin 4 → Bool := fun x j => decide (x ≠ j)

example : IsDesign 4 4 3 3 2 compl4 := by
  unfold IsDesign compl4; decide

/-! ## Concrete checks of the conclusion -/

/-- Fano, `v = 7` odd, `(7-1)/2 = 3`: the equation is `x² - 2y² + z² = 0`,
and `(1, 1, 1)` solves it: `1 - 2 + 1 = 0`. -/
example : ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    x ^ 2 - ((3 : ℕ) - ((1 : ℕ) : ℤ)) * y ^ 2 - (-1 : ℤ) ^ ((7 - 1) / 2) * ((1 : ℕ) : ℤ) * z ^ 2 = 0 :=
  ⟨1, 1, 1, Or.inl one_ne_zero, by norm_num⟩

/-- `v = 4` even: `k - λ = 3 - 2 = 1 = 1²`. -/
example : ∃ m : ℤ, ((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = m ^ 2 := ⟨1, by norm_num⟩

/-- The arithmetic consequences hold for both examples: `λ(v-1) = k(k-1)`
(`1·6 = 3·2`, `2·3 = 3·2`). -/
example : 1 * (7 - 1) = 3 * (3 - 1) ∧ 2 * (4 - 1) = 3 * (3 - 1) := by decide

/-- The statement has teeth: `(22, 22, 7, 7, 2)` satisfies `λ(v-1) = k(k-1)`
(`2·21 = 42 = 7·6`), `v = 22` is even, but `k - λ = 5` is not a square, so the
statement rules out such a design. -/
example : 2 * (22 - 1) = 7 * (7 - 1) ∧ ¬ ∃ m : ℤ, ((7 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = m ^ 2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨m, hm⟩
  push_cast at hm
  have h1 : m ≤ 2 := by nlinarith
  have h2 : -2 ≤ m := by nlinarith
  interval_cases m <;> omega

end TuriMath.BruckRyserChowla.B
