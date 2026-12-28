import Helpers.Averages
/-! Positivity for Gram matrices, using only that each weight is nonnegative.
All row and dictionary data are arbitrary in these lemmas. -/
noncomputable section
open Finset Daykin


namespace Six

def form (rows : List Row) (k l : Key) (C D : ℝ) : ℝ :=
  C * (inner rows k l : ℝ) + D * (inner rows k k : ℝ)

lemma form_cons (row : Row) (rows : List Row) (k l : Key) (C D : ℝ) :
    form (row :: rows) k l C D =
      (row.weight : ℝ) * (C * row.value k * row.value l + D * (row.value k : ℝ)^2) +
        form rows k l C D := by
  simp only [form,inner,List.map_cons,List.sum_cons]
  push_cast
  ring

lemma gram_nonneg {α : Type} [Fintype α] (rows : List Row)
    (k l : α → Key) (C D : α → α → ℝ)
    (h : ∀ row : Row, 0 ≤ ∑ x, ∑ y, (C x y * row.value (k x) * row.value (l y) +
       D x y * (row.value (k x) : ℝ)^2)) :
    0 ≤ ∑ x, ∑ y, form rows (k x) (l y) (C x y) (D x y) := by
  induction rows with
  | nil => simp [form, inner]
  | cons row rows ih =>
    simp only [form_cons,sum_add_distrib,← mul_sum]
    have hr := h row
    simp only [sum_add_distrib] at hr
    exact add_nonneg (mul_nonneg (by positivity) hr) ih

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def label (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (S : Mark) (x : Cube ι) : Key :=
  profile (wave f u (root a b) white) (wave f u S x)

omit [DecidableEq ι] [Fintype ι] in
lemma label_shift (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (y : Cube ι) (w : V)
    (hw : third a b w = true) :
    label a b f u (second a b) y = label a b f u (first a b) (y ⊞ u.val w) :=
  profile_shift a b f u w hw y _

lemma squares_nonneg {a b : V} (hab : Valid a b) (f : Cube ι → ℝ)
    (u : Lin ι) (rows : List Row) :
    0 ≤ ∑ x, ∑ y, form rows (label a b f u (first a b) x)
      (label a b f u (second a b) y) 1 0 := by
  apply gram_nonneg rows _ _ (fun _ _ => 1) (fun _ _ => 0)
  intro row
  simp only [zero_mul,add_zero,one_mul]
  apply square_test hab u (fun x => (row.value (label a b f u (first a b) x) : ℝ))
    (fun y => (row.value (label a b f u (second a b) y) : ℝ))
  intro w hw y
  simp only [label_shift a b f u y w hw,sgn_zero,Int.cast_one,one_mul]

lemma spec_nonneg {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) {r : ℝ} (hr : Ray f r) (rows : List Row)
    (c : V) (X Y : Cube ι → ℝ) (h : Aligned a b u c X Y) :
    0 ≤ ∑ x, ∑ y, form rows (label a b f u (first a b) x) (label a b f u (second a b) y)
      (crossTerm a b f u c x y * X x * Y y) (diag a b f u r y * (X x)^2) := by
  apply gram_nonneg rows _ _ (fun x y => crossTerm a b f u c x y * X x * Y y)
    (fun x y => diag a b f u r y * (X x)^2)
  intro row
  let g := fun x => X x * (row.value (label a b f u (first a b) x) : ℝ)
  let j := fun y => Y y * (row.value (label a b f u (second a b) y) : ℝ)
  have ha : Aligned a b u c g j := by
    intro w hw y
    simp only [g,j,label_shift a b f u y w hw,h w hw,mul_assoc]
  refine le_of_le_of_eq (spectral_test hab hf u hr c g j ha) ?_
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold g j
  ring

lemma plain_nonneg {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) {r : ℝ} (hr : Ray f r) (rows : List Row) :
    0 ≤ ∑ x, ∑ y, form rows (label a b f u (first a b) x) (label a b f u (second a b) y)
      (crossTerm a b f u 0 x y) (diag a b f u r y) := by
  have ha : Aligned a b u 0 (fun _ => 1) (fun _ => 1) := by
    intro w _ y
    simp
  simpa only [one_pow,mul_one] using spec_nonneg hab hf u hr rows 0 _ _ ha

def signedForm (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (r : ℝ)
    (rows : List Row) (c : V) (x y : Cube ι) : ℝ :=
  form rows (label a b f u (first a b) x) (label a b f u (second a b) y)
    (crossTerm a b f u c x y * wave f u (first a b) x c * wave f u (second a b) y c)
    (diag a b f u r y * (wave f u (first a b) x c : ℝ)^2)

lemma signed_nonneg {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) {r : ℝ} (hr : Ray f r) (rows : List Row) (c : V) :
    0 ≤ ∑ x, ∑ y, signedForm a b f u r rows c x y := by
  apply spec_nonneg hab hf u hr rows c (fun x => wave f u (first a b) x c)
    (fun y => wave f u (second a b) y c)
  intro w hw y
  simp only [wave_shift a b f u w hw, Int.cast_mul]

end Six
