import Helpers.Fourier

/-! The second moment and the mixed third moment. -/
open Finset
noncomputable section
namespace Daykin
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def raw (f : Cube ι → ℝ) (s : Cube ι) : ℝ := ∑ x, f x * chi s x
def coeff (f : Cube ι → ℝ) (s : Cube ι) : ℝ := raw f s / size ι
def dens (f : Cube ι → ℝ) : ℝ := (∑ x, f x) / size ι
def modes (ι : Type) [DecidableEq ι] [Fintype ι] : Finset (Cube ι) := univ.erase blank
def Binary (f : Cube ι → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1
def Cross (f g h : Cube ι → ℝ) : Prop :=
  ∀ x y z, f x ≠ 0 → g y ≠ 0 → h z ≠ 0 → ∃ i, x i = false ∧ y i = false ∧ z i = false

@[simp] lemma coeff_blank (f : Cube ι → ℝ) : coeff f blank = dens f := by
  simp [coeff, raw, dens]

theorem raw_second (f : Cube ι → ℝ) :
    ∑ s, (raw f s) ^ 2 = (∑ x, f x * f x) * size ι := by
  simp only [raw, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  calc
    _ = ∑ y, (f x * f y) * (∑ s, chi s x * chi s y) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by simp [orth]

theorem raw_third {f g h : Cube ι → ℝ} (H : Cross f g h) :
    ∑ s, raw f s * raw g s * raw h s = 0 := by
  simp only [raw, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro z _
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  calc
    _ = (f x * g y * h z) * ∑ s, chi s x * chi s y * chi s z := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ = 0 := by
      by_cases hx : f x = 0
      · simp [hx]
      by_cases hy : g y = 0
      · simp [hy]
      by_cases hz : h z = 0
      · simp [hz]
      obtain ⟨i, hi, hj, hk⟩ := H x y z hx hy hz
      rw [orth_three x y z i hi hj hk, mul_zero]

theorem variance {f : Cube ι → ℝ} (H : Binary f) :
    ∑ s ∈ modes ι, (-coeff f s)^2 = dens f * (1 - dens f) := by
  have hs := size_pos ι
  have hf : ∀ x, f x * f x = f x := by
    intro x
    rcases H x with e | e <;> simp [e]
  have hfull : ∑ s, (coeff f s)^2 = dens f := by
    simp only [coeff, div_pow, ← sum_div, raw_second, hf, dens]
    field_simp
  simp only [modes, neg_sq, sum_erase_eq_sub (mem_univ blank), coeff_blank, hfull]
  ring

theorem mixed {f g h : Cube ι → ℝ} (H : Cross f g h) :
    ∑ s ∈ modes ι, (-coeff f s) * (-coeff g s) * (-coeff h s) =
      dens f * dens g * dens h := by
  have hfull : ∑ s, coeff f s * coeff g s * coeff h s = 0 := by
    simp only [coeff, div_mul_div_comm, ← sum_div, raw_third H, zero_div]
  simp only [neg_mul_neg]
  simp only [modes, mul_neg, sum_neg_distrib,
    sum_erase_eq_sub (mem_univ blank), coeff_blank, hfull]
  ring

end Daykin
