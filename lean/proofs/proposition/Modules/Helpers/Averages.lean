import Helpers.Waves
import Helpers.Rayleigh
/-! Each rank-one spectral test is obtained by averaging the Rayleigh
inequality. No independence assumptions on the points of a single cell enter. -/
noncomputable section
open Finset Daykin


namespace Six
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def Aligned (a b : V) (u : Lin ι) (c : V) (g h : Cube ι → ℝ) : Prop :=
  ∀ w, third a b w = true → ∀ y, h y = (sgn c w : ℝ) * g (y ⊞ u.val w)

lemma square_test {a b : V} (hab : Valid a b) (u : Lin ι) (g h : Cube ι → ℝ)
    (ha : Aligned a b u 0 g h) :
    0 ≤ ∑ x, ∑ y, g x * h y := by
  obtain ⟨w,hw⟩ := third_nonempty a b hab
  have ht : ∑ y, h y = ∑ y, g y := by
    simp only [ha w hw,sgn_zero,Int.cast_one,one_mul,sum_shift]
  simp only [← mul_sum,ht,← sum_mul]
  exact mul_self_nonneg _

lemma mean_second {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) :
    ∑ y, (wave f u (second a b) y 0 : ℝ) = 16 * ∑ y, f y := by
  have hn : ∑ w, (if second a b w then (1:ℝ) else 0) = 16 := by
    exact_mod_cast second_size a b hab
  simp only [cast_wave hf,sgn_zero,Int.cast_one,one_mul]
  rw [sum_comm,← hn,sum_mul]
  apply sum_congr rfl
  intro w _
  cases h : second a b w <;> simp [sum_shift]

lemma mean_third_aux {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) (c : V) (g h : Cube ι → ℝ)
    (ha : Aligned a b u c g h) (x : Cube ι) :
    ∑ y, (wave f u (third a b) (x ⊞ y) c : ℝ) * g x * h y =
      16 * ∑ y, f (x ⊞ y) * g x * g y := by
  have hn : ∑ w, (if third a b w then (1:ℝ) else 0) = 16 := by
    exact_mod_cast third_size a b hab
  simp only [cast_wave hf,sum_mul]
  rw [sum_comm,← hn,sum_mul]
  apply sum_congr rfl
  intro w _
  cases hw : third a b w with
  | false => simp
  | true =>
    simp only [↓reduceIte,one_mul]
    rw [← sum_shift (u.val w) (fun y => f (x ⊞ y) * g x * g y)]
    apply sum_congr rfl
    intro y _
    have hs : (sgn c w : ℝ) * sgn c w = 1 := by exact_mod_cast sgn_sq c w
    rw [ha w hw, join_assoc]
    calc
      _ = ((sgn c w : ℝ) * sgn c w) * (f (x ⊞ (y ⊞ u.val w)) * g x * g (y ⊞ u.val w)) := by ring
      _ = _ := by rw [hs,one_mul]

def diag (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (r : ℝ) (y : Cube ι) : ℝ :=
  2 * (wave f u (second a b) y 0 : ℝ) - 4 - r
def crossTerm (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (c : V) (x y : Cube ι) : ℝ :=
  2 * (wave f u (third a b) (x ⊞ y) c : ℝ)

lemma diag_total {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) (r : ℝ) :
    ∑ y, diag a b f u r y = 32 * (∑ y, f y) - (4 + r) * size ι := by
  simp only [diag,sum_sub_distrib,← mul_sum,mean_second hab hf,sum_const,
    card_univ,nsmul_eq_mul,size]
  ring

theorem spectral_test {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) {r : ℝ} (hr : Ray f r) (c : V)
    (g h : Cube ι → ℝ) (ha : Aligned a b u c g h) :
    0 ≤ ∑ x, ∑ y, (crossTerm a b f u c x y * g x * h y + diag a b f u r y * (g x)^2) := by
  have hcross (x : Cube ι) :
      ∑ y, crossTerm a b f u c x y * g x * h y = 32 * ∑ y, f (x ⊞ y) * g x * g y := by
    rw [show (32:ℝ) = 2 * 16 by norm_num,mul_assoc,← mean_third_aux hab hf u c g h ha x]
    simp only [crossTerm,mul_assoc,← mul_sum]
  simp only [sum_add_distrib,hcross,← sum_mul,diag_total hab hf,← mul_sum]
  exact hr g

end Six
