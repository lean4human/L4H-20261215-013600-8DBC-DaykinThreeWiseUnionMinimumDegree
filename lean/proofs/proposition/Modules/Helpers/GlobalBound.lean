import Helpers.LocalBound
import Helpers.FiniteLemma
/-! The exact averaging argument, summing first over translations and
then over all linear maps. -/
open Daykin Finset
noncomputable section


namespace Six

lemma rotate_sum {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem integrate (a b : V) (W : Lin ι → ℝ)
    (h : ∀ u, 0 ≤ ∑ x, ∑ y, W (tilt a b x y u)) : 0 ≤ ∑ u, W u := by
  have hh : 0 ≤ ∑ u, ∑ x, ∑ y, W (tilt a b x y u) := sum_nonneg fun u _ => h u
  rw [rotate_sum (fun u x y => W (tilt a b x y u))] at hh
  have he (x y : Cube ι) : ∑ u, W (tilt a b x y u) = ∑ u, W u :=
    Equiv.sum_comp (tilt a b x y) W
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hh
  have hn : (0:ℝ) < Fintype.card (Cube ι) := size_pos ι
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hh hn) hn

def bill (r : ℝ) (B : Mark) := (score B : ℝ) - r * energy B

lemma bill_split (r : ℝ) (B : Mark) :
    bill r B = ∑ a, ∑ b, penalty r (localMark a b B) := by
  simp only [bill,score,energy,Int.cast_sum,mul_sum,penalty,sum_sub_distrib]

theorem average_nonneg {f : Cube ι → ℝ} (hf : Binary f) {r : ℝ} (hr : Ray f r) :
    0 ≤ ∑ u, bill r (mark f u) := by
  simp_rw [bill_split]
  rw [rotate_sum (fun u a b => penalty r (localMark a b (mark f u)))]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
    integrate a b (fun u => penalty r (localMark a b (mark f u)))
      (fun u => pair_nonneg a b hf u hr)

variable [Six.Evidence]

theorem all_zero {f : Cube ι → ℝ} (hf : Binary f) (hs : Free f) {r : ℝ} (hr : Ray f r)
    (hp : 0 ≤ r) (u : Lin ι) : bill r (mark f u) = 0 := by
  have hw (v : Lin ι) : bill r (mark f v) ≤ 0 := by
    obtain ⟨h1,h2,_⟩ := finite_lemma _ (mark_cap hs v)
    have he : (0:ℝ) ≤ energy (mark f v) := by exact_mod_cast h2
    have hc : (score (mark f v) : ℝ) ≤ 0 := by exact_mod_cast h1
    exact sub_nonpos.mpr (hc.trans (mul_nonneg hp he))
  apply le_antisymm (hw u)
  by_contra! h
  have bad : (∑ v, bill r (mark f v)) < 0 :=
    sum_neg' (fun v _ => hw v) ⟨u,mem_univ u,h⟩
  exact (not_lt_of_ge (average_nonneg hf hr)) bad

theorem polar {f : Cube ι → ℝ} (hf : Binary f) (hs : Free f) {r : ℝ} (hr : Ray f r)
    (hp : 0 < r) (u : Lin ι) : pop (mark f u) = 0 ∨ pop (mark f u) = 32 :=
  (strict_score (mark_cap hs u) r hp).2 (all_zero hf hs hr hp.le u)

theorem impossible {f : Cube ι → ℝ} (hf : Binary f) (hs : Free f) {r : ℝ} (hr : Ray f r)
    (hp : 0 < r) : False := by
  let g := fun x => 1 - 2 * f x
  have hg : ∀ x, g x ^ 2 = 1 := by
    intro x
    rcases hf x with hx | hx <;> norm_num [g,hx]
  apply ray_obstruction hp.le hr g hg
  intro x y
  have hh := polar hf hs hr hp (tilt 1 2 x y origin)
  rw [mark_line f hs] at hh
  rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> rcases hf (x ⊞ y) with hz | hz <;>
    (try norm_num [g,hx,hy,hz]) <;> norm_num [hx,hy,hz] at hh

theorem spectral_bound {f : Cube ι → ℝ} (hf : Binary f) (hs : Free f) :
    ∃ s, dens f + coeff f s ≤ (1:ℝ)/8 := by
  by_contra! h
  obtain ⟨r,hp,hr⟩ := strict_ray f h
  exact impossible hf hs hr hp


end Six
