import Theorems.BruckRyserChowla.A
import Theorems.BruckRyserChowla.B

/-! # Equivalence of statements A (family of finsets) and B (incidence table) -/

namespace TuriMath.BruckRyserChowla

open Finset

/-- Translate the conclusions (they differ only in how "square" / "nontrivial" are phrased). -/
private lemma concl_iff (v k lam : ℕ) :
    ((Even v → IsSquare ((k : ℤ) - lam)) ∧
      (Odd v → ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
        x ^ 2 - ((k : ℤ) - lam) * y ^ 2 - (-1 : ℤ) ^ ((v - 1) / 2) * (lam : ℤ) * z ^ 2 = 0)) ↔
    ((Even v → ∃ m : ℤ, (k : ℤ) - lam = m ^ 2) ∧
      (Odd v → ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        x ^ 2 - ((k : ℤ) - lam) * y ^ 2 - (-1 : ℤ) ^ ((v - 1) / 2) * lam * z ^ 2 = 0)) := by
  have hs : IsSquare ((k : ℤ) - lam) ↔ ∃ m : ℤ, (k : ℤ) - lam = m ^ 2 := by
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm]; ring⟩
    · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm]; ring⟩
  have hn : ∀ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ↔ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) := by
    intro x y z; tauto
  simp only [hs, hn]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA v b r k lam inc hd hvb
    obtain ⟨h1, h2, h3, h4, hk, hr, hl⟩ := hd
    have := hA v b r k lam (fun j => univ.filter (fun x => inc x j = true))
      ⟨h1, h2, h3, h4, hk, by
        intro x; simpa using hr x, by
        intro x y hxy; simpa using hl x y hxy⟩ hvb
    exact (concl_iff v k lam).1 this
  · intro hB v b r k lam Bl hd hvb
    obtain ⟨h1, h2, h3, h4, hk, hr, hl⟩ := hd
    have := hB v b r k lam (fun x j => decide (x ∈ Bl j))
      ⟨h1, h2, h3, h4, by intro j; simpa using hk j, by
        intro x; simpa using hr x, by
        intro x y hxy; simpa using hl x y hxy⟩ hvb
    exact (concl_iff v k lam).2 this

end TuriMath.BruckRyserChowla
