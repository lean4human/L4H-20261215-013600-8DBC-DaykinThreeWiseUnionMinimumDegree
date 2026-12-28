import Helpers.Cayley
/-! A quantitative Rayleigh inequality on the large cube. -/


open Finset
noncomputable section
namespace Daykin
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def Ray (f : Cube ι → ℝ) (r : ℝ) : Prop :=
  ∀ g : Cube ι → ℝ, 0 ≤ 32 * edge f g +
    (32 * (∑ x, f x) - (4 + r) * size ι) * (∑ x, g x ^ 2)

theorem ray_of_spectrum (f : Cube ι → ℝ) (r : ℝ)
    (h : ∀ s, 4 + r ≤ 32 * (dens f + coeff f s)) : Ray f r := by
  have hn := size_pos ι
  intro g
  let C := 32 * (∑ x, f x) - (4 + r) * size ι
  have he (s : Cube ι) : 0 ≤ 32 * raw f s + C := by
    have hp := h s
    unfold dens coeff at hp
    rw [← add_div, ← mul_div_assoc, le_div_iff₀ hn] at hp
    unfold C
    linarith
  have aux : 0 ≤ ∑ s, (32 * raw f s + C) * (raw g s)^2 :=
    sum_nonneg fun s _ => mul_nonneg (he s) (sq_nonneg _)
  simp only [add_mul,mul_assoc, sum_add_distrib, ← mul_sum] at aux
  rw [raw_edge, raw_second] at aux
  apply nonneg_of_mul_nonneg_left _ hn
  change 0 ≤ (32 * edge f g + C * (∑ x, g x ^ 2)) * size ι
  simpa only [sq,add_mul,mul_assoc] using aux

theorem strict_ray (f : Cube ι → ℝ)
    (h : ∀ s, (1:ℝ) / 8 < dens f + coeff f s) : ∃ r : ℝ, 0 < r ∧ Ray f r := by
  obtain ⟨s,_,hs⟩ := exists_min_image (univ : Finset (Cube ι)) (coeff f) univ_nonempty
  refine ⟨32 * (dens f + coeff f s) - 4, by linarith [h s], ray_of_spectrum f _ ?_⟩
  intro t
  linarith [hs t (mem_univ t)]

lemma ray_obstruction {f : Cube ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : Ray f r)
    (g : Cube ι → ℝ) (hunit : ∀ x, g x ^ 2 = 1)
    (hedge : ∀ x y, f (x ⊞ y) * g x * g y = -f (x ⊞ y)) : False := by
  have hm (x : Cube ι) : ∑ y, f (x ⊞ y) = ∑ y, f y := by
    simp_rw [join_comm x]
    apply sum_shift
  have hfull : edge f g = -(size ι * (∑ y, f y)) := by
    simp [edge,hedge,sum_neg_distrib,hm,size]
  have ht := h g
  have hg : (∑ x, g x ^ 2) = size ι := by simp [hunit,size]
  rw [hfull,hg] at ht
  have hp := size_pos ι
  have hh : 0 < (4 + r) * size ι * size ι := by positivity
  linarith

lemma high_degree_spectral [Nonempty ι] {f : Cube ι → ℝ} (hf : Down f)
    (h : ∀ i, (1:ℝ)/8 < dens (slice f i true)) :
    ∀ s, (1:ℝ)/8 < dens f + coeff f s := by
  intro s
  by_cases he : s = blank
  · rw [he,coeff_blank]
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    linarith [h i, dens_pair f i, dens_high_le_low hf i]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hu : s i = true := by simpa [blank] using hi
  linarith [bias hf hu, neg_le_abs (coeff f s), h i]

end Daykin
