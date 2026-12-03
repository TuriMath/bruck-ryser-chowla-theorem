import Mathlib
import Theorems.BruckRyserChowla.A
import Theorems.BruckRyserChowla.Core

namespace TuriMath.BruckRyserChowla

open Finset Matrix Aux

/-- The incidence matrix over `ℚ`: point `x`, block `j`. -/
def inc {v : ℕ} (B : Fin v → Finset (Fin v)) : Fin v → Fin v → ℚ :=
  fun x j => if x ∈ B j then 1 else 0

section facts
variable {v r k lam : ℕ} {B : Fin v → Finset (Fin v)}

lemma inc_pair (hl : ∀ x y : Fin v, x ≠ y → (univ.filter (fun i => x ∈ B i ∧ y ∈ B i)).card = lam)
    (hr : ∀ x : Fin v, (univ.filter (fun i => x ∈ B i)).card = r) (x y : Fin v) :
    ∑ j, inc B x j * inc B y j = if x = y then (r : ℚ) else (lam : ℚ) := by
  have : ∀ j, inc B x j * inc B y j = if (x ∈ B j ∧ y ∈ B j) then 1 else 0 := by
    intro j; simp only [inc]; split_ifs <;> simp_all
  simp only [this, Finset.sum_boole]
  by_cases h : x = y
  · subst h; simp [hr x]
  · simp [h, hl x y h]

lemma inc_col (hk : ∀ i, (B i).card = k) (j : Fin v) : ∑ x, inc B x j = k := by
  have : ∀ x, inc B x j = if x ∈ B j then 1 else 0 := fun x => rfl
  simp only [this, Finset.sum_boole]
  simp [hk j]

lemma inc_row (hr : ∀ x : Fin v, (univ.filter (fun i => x ∈ B i)).card = r) (x : Fin v) :
    ∑ j, inc B x j = r := by
  simp only [inc, Finset.sum_boole]
  simp [hr x]

lemma design_arith (hv : 0 < v)
    (hl : ∀ x y : Fin v, x ≠ y → (univ.filter (fun i => x ∈ B i ∧ y ∈ B i)).card = lam)
    (hr : ∀ x : Fin v, (univ.filter (fun i => x ∈ B i)).card = r)
    (hk : ∀ i, (B i).card = k) :
    r = k ∧ (lam : ℚ) * v + k = k * k + lam := by
  have s1 : ∑ x, ∑ j, inc B x j = v * r := by simp [inc_row hr]
  have s2 : ∑ x, ∑ j, inc B x j = v * k := by
    rw [Finset.sum_comm]; simp [inc_col hk]
  have hrk : (r : ℚ) = k := by
    have : (v : ℚ) * r = v * k := by rw [← s1, s2]
    have hv' : (v : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hv' this
  refine ⟨by exact_mod_cast hrk, ?_⟩
  let x0 : Fin v := ⟨0, hv⟩
  have t1 : ∑ y, ∑ j, inc B x0 j * inc B y j = k * r := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ y, inc B x0 j * inc B y j = inc B x0 j * k := by
      intro j; rw [← Finset.mul_sum, inc_col hk]
    simp only [this]
    rw [← Finset.sum_mul, inc_row hr]; ring
  have t2 : ∑ y, ∑ j, inc B x0 j * inc B y j = v * lam + (r - lam) := by
    have : ∀ y, ∑ j, inc B x0 j * inc B y j = lam + (if x0 = y then ((r : ℚ) - lam) else 0) := by
      intro y; rw [inc_pair hl hr]; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul]
  rw [t1] at t2
  rw [hrk] at t2
  linarith

lemma inc_mul_transpose (hv : 0 < v)
    (hl : ∀ x y : Fin v, x ≠ y → (univ.filter (fun i => x ∈ B i ∧ y ∈ B i)).card = lam)
    (hr : ∀ x : Fin v, (univ.filter (fun i => x ∈ B i)).card = r) :
    Matrix.of (inc B) * (Matrix.of (inc B))ᵀ = ((r : ℚ) - lam) • (1 : Matrix (Fin v) (Fin v) ℚ)
      + (lam : ℚ) • Matrix.of (fun _ _ => (1 : ℚ)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, inc_pair hl hr, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases h : x = y <;> simp [h]

end facts

/-- ℕ-indexed extension of a matrix. -/
def ext {v : ℕ} (R : Matrix (Fin v) (Fin v) ℚ) (i j : ℕ) : ℚ :=
  if h : i < v ∧ j < v then R ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma quad_form {v : ℕ} (N R : Matrix (Fin v) (Fin v) ℚ) (m l : ℚ)
    (hNN : N * Nᵀ = m • (1 : Matrix (Fin v) (Fin v) ℚ) + l • Matrix.of (fun _ _ => (1 : ℚ)))
    (hR : Nᵀ * R = 1) (x : ℕ → ℚ) :
    ∑ i ∈ range v, (x i) ^ 2
      = m * ∑ i ∈ range v, (∑ j ∈ range v, ext R i j * x j) ^ 2
        + l * (∑ i ∈ range v, ∑ j ∈ range v, ext R i j * x j) ^ 2 := by
  let xF : Fin v → ℚ := fun i => x i
  let y : Fin v → ℚ := R *ᵥ xF
  have hY : ∀ i : Fin v, ∑ j ∈ range v, ext R i j * x j = y i := by
    intro i
    rw [Finset.sum_range]
    simp [ext, y, Matrix.mulVec, dotProduct, xF]
  have e1 : xF = Nᵀ *ᵥ y := by simp [y, Matrix.mulVec_mulVec, hR]
  have e2 : xF ⬝ᵥ xF = m * (y ⬝ᵥ y) + l * (∑ i, y i) ^ 2 := by
    rw [e1]
    have : (Nᵀ *ᵥ y) ⬝ᵥ (Nᵀ *ᵥ y) = (N *ᵥ (Nᵀ *ᵥ y)) ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [this, Matrix.mulVec_mulVec, hNN]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_dotProduct,
      smul_dotProduct]
    have hJ : (Matrix.of (fun (_ _ : Fin v) => (1 : ℚ))) *ᵥ y = fun _ => ∑ i, y i := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hJ]
    simp [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
  have a1 : ∑ i ∈ range v, (∑ j ∈ range v, ext R i j * x j) ^ 2 = ∑ i, (y i) ^ 2 := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun i _ => by rw [hY i])
  have a2 : ∑ i ∈ range v, ∑ j ∈ range v, ext R i j * x j = ∑ i, y i := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun i _ => by rw [hY i])
  have a3 : ∑ i ∈ range v, (x i) ^ 2 = ∑ i, (xF i) ^ 2 := by
    rw [Finset.sum_range]
  rw [a1, a2, a3]
  simpa [dotProduct, sq] using e2

lemma ratToInt (X Y Z : ℚ) (h : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) :
    ∃ x y z : ℤ, ∃ D : ℚ, D ≠ 0 ∧ (x : ℚ) = D * X ∧ (y : ℚ) = D * Y ∧ (z : ℚ) = D * Z ∧
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) := by
  have hX : (X.den : ℚ) ≠ 0 := by exact_mod_cast X.den_nz
  have hY : (Y.den : ℚ) ≠ 0 := by exact_mod_cast Y.den_nz
  have hZ : (Z.den : ℚ) ≠ 0 := by exact_mod_cast Z.den_nz
  set D : ℚ := X.den * Y.den * Z.den with hD
  have hD0 : D ≠ 0 := by simp [hD, hX, hY, hZ]
  refine ⟨X.num * (Y.den * Z.den), Y.num * (X.den * Z.den), Z.num * (X.den * Y.den), D, hD0,
    ?_, ?_, ?_, ?_⟩
  · push_cast; rw [hD]; rw [← Rat.mul_den_eq_num X]; ring
  · push_cast; rw [hD]; rw [← Rat.mul_den_eq_num Y]; ring
  · push_cast; rw [hD]; rw [← Rat.mul_den_eq_num Z]; ring
  · rcases h with h | h | h
    · left
      have : X.num ≠ 0 := Rat.num_ne_zero.mpr h
      have : Y.den * Z.den ≠ 0 := by positivity
      simp_all
    · right; left
      have : Y.num ≠ 0 := Rat.num_ne_zero.mpr h
      have : X.den * Z.den ≠ 0 := by positivity
      simp_all
    · right; right
      have : Z.num ≠ 0 := Rat.num_ne_zero.mpr h
      have : X.den * Y.den ≠ 0 := by positivity
      simp_all


theorem main : A.Statement := by
  intro v b r k lam B hd hvb
  subst hvb
  obtain ⟨h1, h2, h3, h4, hk, hr, hl⟩ := hd
  have hv0 : 0 < v := by omega
  obtain ⟨hrk, har⟩ := design_arith hv0 hl hr hk
  subst hrk
  have har' : lam * v + r = r * r + lam := by exact_mod_cast har
  have hlt : lam < r := by
    by_contra hcon
    push_neg at hcon
    have e1 : lam * (r + 1) ≤ lam * v := Nat.mul_le_mul_left lam (by omega)
    have e2 : r * r ≤ lam * r := Nat.mul_le_mul_right r hcon
    nlinarith
  obtain ⟨mN, hmN⟩ : ∃ mN, r = lam + mN := ⟨r - lam, by omega⟩
  have hmpos : 0 < mN := by omega
  have hmQ : ((r : ℚ) - lam) = mN := by rw [hmN]; push_cast; ring
  have hm0 : ((r : ℚ) - lam) ≠ 0 := by rw [hmQ]; exact_mod_cast hmpos.ne'
  have hNN := inc_mul_transpose hv0 hl hr
  set N : Matrix (Fin v) (Fin v) ℚ := Matrix.of (inc B) with hN
  -- determinant
  have hdet : (N.det) ^ 2 = ((r : ℚ) - lam) ^ (v - 1) * (r : ℚ) ^ 2 := by
    have := congrArg Matrix.det hNN
    rw [Matrix.det_mul, Matrix.det_transpose, detJ v hv0 _ _ hm0] at this
    rw [sq, this]
    congr 1
    nlinarith [har]
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  refine ⟨?_, ?_⟩
  · -- even case
    intro hev
    obtain ⟨s, hs⟩ : ∃ s, v - 1 = 2 * s + 1 := by obtain ⟨u, hu⟩ := hev; exact ⟨u - 1, by omega⟩
    rw [hs] at hdet
    have hms : ((r : ℚ) - lam) ^ s * r ≠ 0 := mul_ne_zero (pow_ne_zero _ hm0) hr0
    have hsq : IsSquare (((r : ℤ) - lam : ℤ) : ℚ) := by
      refine ⟨N.det / (((r : ℚ) - lam) ^ s * r), ?_⟩
      push_cast
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hms), hdet]
      ring
    exact Rat.isSquare_intCast_iff.mp hsq
  · intro hodd
    have hdet0 : N.det ≠ 0 := by
      intro h0
      have h5 : ((r : ℚ) - lam) ^ (v - 1) * (r : ℚ) ^ 2 = 0 := by rw [← hdet, h0]; simp
      exact mul_ne_zero (pow_ne_zero _ hm0) (pow_ne_zero _ hr0) h5
    have hR : Nᵀ * (Nᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet0)
    have H := quad_form N (Nᵀ)⁻¹ _ _ hNN hR
    obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares mN
    have hmQ' : ((r : ℚ) - lam) = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 := by
      rw [hmQ]; exact_mod_cast habcd.symm
    rw [hmQ'] at H
    obtain ⟨u, hu⟩ := hodd
    rcases Nat.even_or_odd u with ⟨t, ht⟩ | ⟨t, ht⟩
    · -- v = 4t+1
      have hv : v = 4 * t + 1 := by omega
      have hexp : (v - 1) / 2 = 2 * t := by omega
      have H' : ∀ x : ℕ → ℚ, ∑ i ∈ range (4 * t + 1), (x i) ^ 2
          = ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) *
              ∑ i ∈ range (4 * t + 1), (∑ j ∈ range (4 * t + 1), ext (Nᵀ)⁻¹ i j * x j) ^ 2
            + (lam : ℚ) * (∑ i ∈ range (4 * t + 1), ∑ j ∈ range (4 * t + 1), ext (Nᵀ)⁻¹ i j * x j) ^ 2 := by
        intro x; rw [← hv]; exact H x
      obtain ⟨Y, Z, hYZ⟩ := core1 t a b c d lam (ext (Nᵀ)⁻¹) H'
      obtain ⟨x, y, z, D, hD, hx, hy, hz, hne⟩ := ratToInt 1 Y Z (Or.inl one_ne_zero)
      refine ⟨x, y, z, ?_, ?_⟩
      · rintro ⟨h1', h2', h3'⟩; tauto
      · apply Int.cast_injective (α := ℚ)
        rw [hexp]
        push_cast
        rw [hx, hy, hz, pow_mul]
        norm_num
        rw [← hmQ'] at hYZ
        linear_combination D ^ 2 * hYZ
    · -- v = 4t+3
      have hv : v = 4 * t + 3 := by omega
      have hexp : (v - 1) / 2 = 2 * t + 1 := by omega
      have H' : ∀ x : ℕ → ℚ, ∑ i ∈ range (4 * t + 3), (x i) ^ 2
          = ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) *
              ∑ i ∈ range (4 * t + 3), (∑ j ∈ range (4 * t + 3), ext (Nᵀ)⁻¹ i j * x j) ^ 2
            + (lam : ℚ) * (∑ i ∈ range (4 * t + 3), ∑ j ∈ range (4 * t + 3), ext (Nᵀ)⁻¹ i j * x j) ^ 2 := by
        intro x; rw [← hv]; exact H x
      obtain ⟨X, Z, hXZ⟩ := core3 t a b c d lam (ext (Nᵀ)⁻¹) H'
      obtain ⟨x, y, z, D, hD, hx, hy, hz, hne⟩ := ratToInt X 1 Z (Or.inr (Or.inl one_ne_zero))
      refine ⟨x, y, z, ?_, ?_⟩
      · rintro ⟨h1', h2', h3'⟩; tauto
      · apply Int.cast_injective (α := ℚ)
        rw [hexp]
        push_cast
        have hneg : ((-1 : ℚ)) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hx, hy, hz, hneg]
        rw [← hmQ'] at hXZ
        linear_combination D ^ 2 * hXZ

end TuriMath.BruckRyserChowla
