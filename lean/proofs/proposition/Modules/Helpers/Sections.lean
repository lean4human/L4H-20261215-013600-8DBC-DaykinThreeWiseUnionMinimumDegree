import Helpers.Moments

/-! Conditioning on a point of minimum degree. The sections live on
    the full cube and simply ignore that point. -/
open Finset
noncomputable section
namespace Daykin
variable {ι : Type} [DecidableEq ι]

def Down (f : Cube ι → ℝ) : Prop :=
  ∀ x y, (∀ i, x i = true → y i = true) → f y ≤ f x

def slice (f : Cube ι → ℝ) (i : ι) (v : Bool) (x : Cube ι) : ℝ := f (put x i v)

lemma slice_same (f : Cube ι → ℝ) (i : ι) (v w : Bool) :
    slice (slice f i v) i w = slice f i v := by
  funext x
  unfold slice
  congr 1
  funext j
  by_cases h : j = i <;> simp [put, h]

lemma slice_switch (f : Cube ι → ℝ) {i j : ι} (h : j ≠ i) (v w : Bool) :
    slice (slice f i v) j w = slice (slice f j w) i v := by
  funext x
  unfold slice
  congr 1
  funext k
  by_cases e : k = j
  · subst k; simp [h]
  · simp [put, e]

lemma down_slice {f : Cube ι → ℝ} (H : Down f) (i : ι) (v : Bool) :
    Down (slice f i v) := by
  intro x y h
  apply H
  intro j
  by_cases e : j = i
  · subst j; simp
  · simpa [e] using h j

lemma high_le_low {f : Cube ι → ℝ} (H : Down f) (i : ι) (x : Cube ι) :
    slice f i true x ≤ slice f i false x := by
  apply H
  intro j
  by_cases e : j = i <;> simp [put, e]

lemma binary_slice {f : Cube ι → ℝ} (H : Binary f) (i : ι) (v : Bool) :
    Binary (slice f i v) := fun x => H (put x i v)

lemma cross_slice {f : Cube ι → ℝ} (H : Cross f f f) (i : ι) (u v : Bool) :
    Cross (slice f i u) (slice f i v) (slice f i true) := by
  intro x y z hx hy hz
  obtain ⟨j, a, b, c⟩ := H (put x i u) (put y i v) (put z i true) hx hy hz
  have h : j ≠ i := by rintro rfl; simp at c
  exact ⟨j, by simpa [h] using a, by simpa [h] using b, by simpa [h] using c⟩

lemma point_pair (f : Cube ι → ℝ) (i : ι) (x : Cube ι) :
    (f x = slice f i false x ∧ f (tog i x) = slice f i true x) ∨
    (f x = slice f i true x ∧ f (tog i x) = slice f i false x) := by
  have e : put x i (x i) = x := by
    funext j
    by_cases hj : j = i <;> simp [put, hj]
  unfold slice tog
  cases h : x i
  · rw [h] at e
    exact Or.inl ⟨congrArg f e.symm, rfl⟩
  · rw [h] at e
    exact Or.inr ⟨congrArg f e.symm, rfl⟩

variable [Fintype ι]

lemma dens_pair (f : Cube ι → ℝ) (i : ι) :
    dens (slice f i false) + dens (slice f i true) = 2 * dens f := by
  unfold dens
  rw [← add_div, ← sum_add_distrib]
  have he : ∀ x, slice f i false x + slice f i true x = f x + f (tog i x) := by
    intro x
    rcases point_pair f i x with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a, b]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_tog]
  ring

lemma dens_high_le_low {f : Cube ι → ℝ} (H : Down f) (i : ι) :
    dens (slice f i true) ≤ dens (slice f i false) := by
  apply div_le_div_of_nonneg_right _ (size_pos ι).le
  exact sum_le_sum fun x _ => high_le_low H i x

lemma bias_raw {f : Cube ι → ℝ} (H : Down f) {s : Cube ι} {i : ι} (hi : s i = true) :
    2 * |raw f s| ≤ (∑ x, slice f i false x) - ∑ x, slice f i true x := by
  have he : 2 * raw f s = ∑ x, (f x - f (tog i x)) * chi s x := by
    have ht := sum_tog i (fun x => f x * chi s x)
    simp only [chi_tog_right i s _ hi, mul_neg, sum_neg_distrib] at ht
    simp only [raw, sub_mul, sum_sub_distrib]
    linarith
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, chi_abs, mul_one]
  have h := high_le_low H i x
  rcases point_pair f i x with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a, b, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [a, b, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

theorem bias {f : Cube ι → ℝ} (H : Down f) {s : Cube ι} {i : ι} (hi : s i = true) :
    |coeff f s| ≤ dens f - dens (slice f i true) := by
  have ht : 2 * |coeff f s| ≤ dens (slice f i false) - dens (slice f i true) := by
    unfold coeff dens
    rw [abs_div, abs_of_pos (size_pos ι), ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (bias_raw H hi) (size_pos ι).le
  linarith [dens_pair f i]

theorem diamond {f : Cube ι → ℝ} (H : Down f) {p : ι}
    (hp : ∀ j, dens (slice f p true) ≤ dens (slice f j true))
    (s : Cube ι) (hs : s ∈ modes ι) :
    |coeff (slice f p false) s| + |coeff (slice f p true) s| ≤
      dens (slice f p false) - dens (slice f p true) := by
  have hn : s ≠ blank := (mem_erase.mp hs).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hit : s i = true := by simpa [blank] using hi
  have a := bias (down_slice H p false) hit
  have b := bias (down_slice H p true) hit
  by_cases e : i = p
  · subst i
    rw [slice_same] at a b
    linarith [dens_high_le_low H p]
  · rw [slice_switch f e] at a b
    linarith [dens_pair (slice f i true) p, hp i]

end Daykin
