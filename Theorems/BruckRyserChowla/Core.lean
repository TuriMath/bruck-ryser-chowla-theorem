import Mathlib
open Finset Matrix

namespace TuriMath.BruckRyserChowla.Aux

theorem detJ (v : ℕ) (hv : 1 ≤ v) (m l : ℚ) (hm : m ≠ 0) :
    ((m • (1 : Matrix (Fin v) (Fin v) ℚ) + l • Matrix.of fun _ _ => (1:ℚ))).det
      = m ^ (v - 1) * (m + l * v) := by
  have h1 : (m • (1 : Matrix (Fin v) (Fin v) ℚ) + l • Matrix.of fun _ _ => (1:ℚ))
      = m • (1 + (replicateCol Unit (fun _ : Fin v => l / m)) * replicateRow Unit (fun _ : Fin v => (1:ℚ))) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h] <;> field_simp
  rw [h1, det_smul, det_one_add_mul_comm]
  simp [dotProduct]
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp [pow_succ]
  field_simp

/-- Elimination: free variable `x 0 = 1`, variables `x 1 … x p` each equal to `±` a given affine
combination. -/
theorem elim : ∀ (p : ℕ) (C : ℕ → ℕ → ℚ), ∃ x : ℕ → ℚ, x 0 = 1 ∧ ∃ ε : ℕ → ℚ,
    (∀ i < p, ε i = 1 ∨ ε i = -1) ∧
    ∀ i < p, x (i + 1) = ε i * ∑ j ∈ range (p + 1), C i j * x j := by
  intro p
  induction p with
  | zero => intro C; exact ⟨fun j => if j = 0 then 1 else 0, by simp, fun _ => 1, by simp, by simp⟩
  | succ p ih =>
    intro C
    -- choose the sign for the last variable
    obtain ⟨e, he, hne⟩ : ∃ e : ℚ, (e = 1 ∨ e = -1) ∧ 1 - e * C p (p + 1) ≠ 0 := by
      by_cases h : 1 - C p (p + 1) = 0
      · refine ⟨-1, Or.inr rfl, ?_⟩
        intro h2
        have : C p (p+1) = 1 := by linarith
        linarith
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
    set d := 1 - e * C p (p + 1) with hd
    let α : ℕ → ℚ := fun j => e * C p j / d
    let C' : ℕ → ℕ → ℚ := fun i j => C i j + C i (p + 1) * α j
    obtain ⟨x, hx0, ε, hε, hx⟩ := ih C'
    let X : ℕ → ℚ := fun j => if j = p + 1 then ∑ t ∈ range (p + 1), α t * x t else x j
    have hXp : X (p + 1) = ∑ t ∈ range (p + 1), α t * x t := by simp [X]
    have hXlt : ∀ j < p + 1, X j = x j := fun j hj => by simp [X, show j ≠ p + 1 by omega]
    refine ⟨X, by simp [X, hx0], fun i => if i = p then e else ε i, ?_, ?_⟩
    · intro i hi
      by_cases h : i = p
      · simp [h, he]
      · simpa [h] using hε i (by omega)
    · intro i hi
      have hsum : ∑ j ∈ range (p + 1 + 1), C i j * X j
          = ∑ j ∈ range (p + 1), C' i j * x j := by
        rw [Finset.sum_range_succ, hXp]
        have : ∀ j ∈ range (p + 1), C i j * X j = C i j * x j := by
          intro j hj; rw [hXlt j (by simpa using hj)]
        rw [Finset.sum_congr rfl this]
        simp only [C', add_mul, Finset.sum_add_distrib, mul_assoc, mul_sum]
      by_cases h : i = p
      · subst h
        simp only [ite_true]
        rw [Finset.sum_range_succ, hXp]
        have : ∀ j ∈ range (i + 1), C i j * X j = C i j * x j := by
          intro j hj; rw [hXlt j (by simpa using hj)]
        rw [Finset.sum_congr rfl this]
        -- X(p+1) = e * (S + C p (p+1) * X(p+1))
        have key : ∑ t ∈ range (i + 1), α t * x t = e * ((∑ j ∈ range (i + 1), C i j * x j) + C i (i + 1) * ∑ t ∈ range (i + 1), α t * x t) := by
          have h2 : ∑ t ∈ range (i + 1), α t * x t = (e * ∑ j ∈ range (i + 1), C i j * x j) / d := by
            simp only [α, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          have h3 : (∑ t ∈ range (i + 1), α t * x t) * d = e * ∑ j ∈ range (i + 1), C i j * x j := by
            rw [h2]; field_simp
          rw [hd] at h3
          nlinarith [h3, he]
        exact key
      · have hi' : i < p := by omega
        have := hx i hi'
        rw [hXlt (i+1) (by omega), this]
        simp only [h, ite_false]
        rw [hsum]

/-- coefficients of left multiplication by the quaternion `a + b i + c j + d k`. -/
def qm (a b c d : ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => a | 0, 1 => -b | 0, 2 => -c | 0, 3 => -d
  | 1, 0 => b | 1, 1 => a | 1, 2 => -d | 1, 3 => c
  | 2, 0 => c | 2, 1 => d | 2, 2 => a | 2, 3 => -b
  | 3, 0 => d | 3, 1 => -c | 3, 2 => b | 3, 3 => a
  | _, _ => 0

/-- block transform -/
def qblk (a b c d : ℚ) (y : ℕ → ℚ) (i : ℕ) : ℚ :=
  ∑ r ∈ range 4, qm a b c d (i % 4) r * y (4 * (i / 4) + r)

theorem qblk_sq (a b c d : ℚ) (y : ℕ → ℚ) : ∀ s : ℕ,
    ∑ i ∈ range (4 * s), (qblk a b c d y i) ^ 2
      = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ i ∈ range (4 * s), (y i) ^ 2 := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have e : 4 * (s + 1) = 4 * s + 1 + 1 + 1 + 1 := by ring
    have h0 : (4 * s) % 4 = 0 := by omega
    have h1 : (4 * s + 1) % 4 = 1 := by omega
    have h2 : (4 * s + 2) % 4 = 2 := by omega
    have h3 : (4 * s + 3) % 4 = 3 := by omega
    have g0 : (4 * s) / 4 = s := by omega
    have g1 : (4 * s + 1) / 4 = s := by omega
    have g2 : (4 * s + 2) / 4 = s := by omega
    have g3 : (4 * s + 3) / 4 = s := by omega
    have key : (qblk a b c d y (4 * s)) ^ 2 + (qblk a b c d y (4 * s + 1)) ^ 2
        + (qblk a b c d y (4 * s + 2)) ^ 2 + (qblk a b c d y (4 * s + 3)) ^ 2
        = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ((y (4 * s)) ^ 2 + (y (4 * s + 1)) ^ 2
          + (y (4 * s + 2)) ^ 2 + (y (4 * s + 3)) ^ 2) := by
      simp only [qblk, h0, h1, h2, h3, g0, g1, g2, g3, Finset.sum_range_succ, Finset.sum_range_zero, qm, add_zero]
      ring
    rw [e]
    simp only [Finset.sum_range_succ]
    rw [mul_add, mul_add, mul_add, mul_add]
    linarith

/-- linearity of the block transform in `x`. -/
theorem qblk_lin (a b c d : ℚ) (Tn : ℕ → ℕ → ℚ) (x : ℕ → ℚ) (n i : ℕ) :
    qblk a b c d (fun l => ∑ j ∈ range n, Tn l j * x j) i
      = ∑ j ∈ range n, (∑ r ∈ range 4, qm a b c d (i % 4) r * Tn (4 * (i / 4) + r) j) * x j := by
  simp only [qblk, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => by ring))

theorem core1 (t : ℕ) (a b c d l : ℚ) (Tn : ℕ → ℕ → ℚ)
    (H : ∀ x : ℕ → ℚ, ∑ i ∈ range (4 * t + 1), (x i) ^ 2
      = (a^2+b^2+c^2+d^2) * ∑ i ∈ range (4 * t + 1), (∑ j ∈ range (4 * t + 1), Tn i j * x j) ^ 2
        + l * (∑ i ∈ range (4 * t + 1), ∑ j ∈ range (4 * t + 1), Tn i j * x j) ^ 2) :
    ∃ Y Z : ℚ, 1 - (a^2+b^2+c^2+d^2) * Y ^ 2 - l * Z ^ 2 = 0 := by
  set m := a^2+b^2+c^2+d^2 with hm
  obtain ⟨x, hx0, ε, hε, hx⟩ := elim (4 * t) (fun i j => ∑ r ∈ range 4, qm a b c d (i % 4) r * Tn (4 * (i / 4) + r) j)
  set y : ℕ → ℚ := fun i => ∑ j ∈ range (4 * t + 1), Tn i j * x j with hy
  have hu : ∀ i < 4 * t, (x (i + 1)) ^ 2 = (qblk a b c d y i) ^ 2 := by
    intro i hi
    rw [hx i hi, hy, qblk_lin]
    rcases hε i hi with h | h <;> rw [h] <;> ring
  have h1 := H x
  rw [Finset.sum_range_succ', hx0, Finset.sum_congr rfl (fun i hi => hu i (Finset.mem_range.mp hi))] at h1
  have h2 := qblk_sq a b c d y t
  rw [Finset.sum_range_succ (fun i => (y i)^2), Finset.sum_range_succ y] at h1
  refine ⟨y (4 * t), ∑ i ∈ range (4 * t + 1), y i, ?_⟩
  rw [Finset.sum_range_succ y] 
  rw [← hm] at h2
  rw [h2] at h1
  linarith

theorem core3 (t : ℕ) (a b c d l : ℚ) (Tn : ℕ → ℕ → ℚ)
    (H : ∀ x : ℕ → ℚ, ∑ i ∈ range (4 * t + 3), (x i) ^ 2
      = (a^2+b^2+c^2+d^2) * ∑ i ∈ range (4 * t + 3), (∑ j ∈ range (4 * t + 3), Tn i j * x j) ^ 2
        + l * (∑ i ∈ range (4 * t + 3), ∑ j ∈ range (4 * t + 3), Tn i j * x j) ^ 2) :
    ∃ X Z : ℚ, X ^ 2 - (a^2+b^2+c^2+d^2) + l * Z ^ 2 = 0 := by
  set m := a^2+b^2+c^2+d^2 with hm
  set v := 4 * t + 3 with hv
  let Tt : ℕ → ℕ → ℚ := fun l j =>
    if l < v then (if j = 0 then 0 else Tn l (j - 1)) else (if j = 0 then 1 else 0)
  obtain ⟨x, hx0, ε, hε, hx⟩ := elim v
    (fun i j => ∑ r ∈ range 4, qm a b c d (i % 4) r * Tt (4 * (i / 4) + r) j)
  set yt : ℕ → ℚ := fun l => ∑ j ∈ range (v + 1), Tt l j * x j with hyt
  set y : ℕ → ℚ := fun l => ∑ j ∈ range v, Tn l j * x (j + 1) with hy
  have hylt : ∀ l < v, yt l = y l := by
    intro l hl
    simp only [hyt, hy, Tt, hl, ite_true]
    rw [Finset.sum_range_succ']
    simp
  have hyv : yt v = 1 := by
    simp only [hyt, Tt, lt_irrefl, ite_false]
    rw [Finset.sum_range_succ']
    simp [hx0]
  have hu : ∀ i < v, (x (i + 1)) ^ 2 = (qblk a b c d yt i) ^ 2 := by
    intro i hi
    rw [hx i hi, hyt, qblk_lin]
    rcases hε i hi with h | h <;> rw [h] <;> ring
  have h1 := H (fun i => x (i + 1))
  rw [Finset.sum_congr rfl (fun i hi => hu i (Finset.mem_range.mp hi))] at h1
  have h2 := qblk_sq a b c d yt (t + 1)
  have e : 4 * (t + 1) = v + 1 := by omega
  rw [e, Finset.sum_range_succ (fun i => (qblk a b c d yt i) ^ 2), 
    Finset.sum_range_succ (fun i => (yt i) ^ 2), hyv] at h2
  rw [← hm] at h2
  have h3 : ∑ i ∈ range v, (yt i) ^ 2 = ∑ i ∈ range v, (y i) ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by rw [hylt i (Finset.mem_range.mp hi)])
  refine ⟨qblk a b c d yt v, ∑ i ∈ range v, y i, ?_⟩
  rw [h3] at h2
  have h1' : ∑ i ∈ range v, qblk a b c d yt i ^ 2 = m * ∑ i ∈ range v, (y i) ^ 2 + l * (∑ i ∈ range v, y i) ^ 2 := h1
  linarith

end TuriMath.BruckRyserChowla.Aux
