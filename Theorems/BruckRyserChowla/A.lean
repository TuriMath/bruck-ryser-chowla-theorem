import Mathlib

/-!
# Bruck–Ryser–Chowla theorem: statement A (Noether)

Source: Wikipedia, "Bruck–Ryser–Chowla theorem" (lead), with the definition of a
`(v, b, r, k, λ)`-design from Wikipedia, "Block design", section
"Pairwise balanced uniform designs (2-designs or BIBDs)". Issue
TuriMath/bruck-ryser-chowla-theorem#1.

Choices:
* Points are `Fin v`: "a finite set X … v (the number of elements of X)". Any finite set of
  size `v` is a relabelling of `Fin v`, so nothing is lost.
* Blocks are a *family* `B : Fin b → Finset (Fin v)`, indexed by `b` indices, so repeated
  blocks are allowed and `b` is the number of blocks counted with repetition.
* "contained in r blocks" / "in λ blocks" count block *indices* `i : Fin b`, i.e. with
  multiplicity.
* Parameters are `ℕ` (they are counts); `λ` is spelled `lam` (`λ` is a Lean keyword).
* `k - λ`, the equation and its unknowns live in `ℤ`: "is a square" means the square of an
  integer, and "nontrivial solution" means integers `x, y, z`, not all zero.
* The parenthetical "(implying k = r and λ(v − 1) = k(k − 1))" lists consequences, so it is
  not assumed.
-/

namespace TuriMath.BruckRyserChowla.A

/-- `B` is a `(v, b, r, k, λ)`-design (2-design / BIBD) on the points `Fin v`.
* "integers k, r, λ ≥ 1"                                  ↦ `1 ≤ k`, `1 ≤ r`, `1 ≤ lam`
* "a family of k-element subsets of X, called blocks"      ↦ `B : Fin b → Finset (Fin v)`, `∀ i, (B i).card = k`
* "any x in X is contained in r blocks"                    ↦ `#{i | x ∈ B i} = r`
* "any pair of distinct points x and y … in λ blocks"      ↦ `x ≠ y → #{i | x ∈ B i ∧ y ∈ B i} = lam`
* "it is also assumed that v > k"                          ↦ `k < v` -/
def IsDesign (v b r k lam : ℕ) (B : Fin b → Finset (Fin v)) : Prop :=
  1 ≤ k ∧ 1 ≤ r ∧ 1 ≤ lam ∧ k < v ∧
  (∀ i, (B i).card = k) ∧
  (∀ x : Fin v, (Finset.univ.filter (fun i => x ∈ B i)).card = r) ∧
  (∀ x y : Fin v, x ≠ y → (Finset.univ.filter (fun i => x ∈ B i ∧ y ∈ B i)).card = lam)

/-- **Bruck–Ryser–Chowla.**
* "if a (v, b, r, k, λ)-design exists"        ↦ `∀ v b r k lam B, IsDesign v b r k lam B → …`
* "with v = b"                                 ↦ `v = b`
* "if v is even, then k − λ is a square"      ↦ `Even v → IsSquare ((k : ℤ) - lam)`
* "if v is odd, then … has a nontrivial solution"
                                               ↦ `Odd v → ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ …`
* "x² − (k − λ)y² − (−1)^((v−1)/2) λ z² = 0"  ↦ `x ^ 2 - (k - lam) * y ^ 2 - (-1) ^ ((v - 1) / 2) * lam * z ^ 2 = 0`
  (for odd `v`, the natural-number division `(v - 1) / 2` is exact). -/
def Statement : Prop :=
  ∀ (v b r k lam : ℕ) (B : Fin b → Finset (Fin v)),
    IsDesign v b r k lam B → v = b →
      (Even v → IsSquare ((k : ℤ) - lam)) ∧
      (Odd v → ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
        x ^ 2 - ((k : ℤ) - lam) * y ^ 2 - (-1 : ℤ) ^ ((v - 1) / 2) * (lam : ℤ) * z ^ 2 = 0)

/-! ## Sanity: the hypotheses can all hold at once -/

/-- Even case: the symmetric `(4, 4, 3, 3, 2)`-design whose blocks are the complements of
single points. -/
example : ∃ B : Fin 4 → Finset (Fin 4), IsDesign 4 4 3 3 2 B ∧ (4 : ℕ) = 4 :=
  ⟨fun i => Finset.univ.erase i, by unfold IsDesign; decide, rfl⟩

/-- Odd case: the Fano plane, a symmetric `(7, 7, 3, 3, 1)`-design with lines
`{i, i + 1, i + 3}` (mod 7). -/
example : ∃ B : Fin 7 → Finset (Fin 7), IsDesign 7 7 3 3 1 B ∧ (7 : ℕ) = 7 :=
  ⟨fun i => {i, i + 1, i + 3}, by unfold IsDesign; decide, rfl⟩

end TuriMath.BruckRyserChowla.A
