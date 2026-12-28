import Helpers.Degree

/-! We identify subsets with the complements of their incidence vectors.
Thus the neutral element is the full set, and characters multiply under joinC. -/
open Finset
noncomputable section

namespace Daykin
variable {ι : Type}

def white : Cube ι := fun _ => true
def joinC (x y : Cube ι) : Cube ι := fun i => !(xor (x i) (y i))
infixl:65 " ⊞ " => joinC

theorem join_comm (x y : Cube ι) : x ⊞ y = y ⊞ x := by
  funext i
  unfold joinC
  cases x i <;> cases y i <;> rfl

theorem join_assoc (x y z : Cube ι) : x ⊞ y ⊞ z = x ⊞ (y ⊞ z) := by
  funext i
  unfold joinC
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem join_left (x y z : Cube ι) : x ⊞ (y ⊞ z) = y ⊞ (x ⊞ z) := by
  rw [← join_assoc, join_comm x y, join_assoc]

@[simp] lemma join_white (x : Cube ι) : x ⊞ white = x := by
  funext i
  simp [joinC,white]

@[simp] lemma white_join (x : Cube ι) : white ⊞ x = x := by rw [join_comm,join_white]

@[simp] lemma join_self (x : Cube ι) : x ⊞ x = white := by
  funext i
  simp [joinC,white]

@[simp] lemma join_cancel (x y : Cube ι) : x ⊞ y ⊞ y = x := by
  simp [join_assoc]

@[simp] lemma join_cancel' (x y : Cube ι) : x ⊞ (x ⊞ y) = y := by
  rw [← join_assoc,join_self,white_join]

def shift (v : Cube ι) : Cube ι ≃ Cube ι where
  toFun x := x ⊞ v
  invFun x := x ⊞ v
  left_inv _ := join_cancel _ _
  right_inv _ := join_cancel _ _

def Free (f : Cube ι → ℝ) : Prop := ∀ x y, f x ≠ 0 → f y ≠ 0 → f (x ⊞ y) = 0

lemma cross_free {f : Cube ι → ℝ} (h : Cross f f f) : Free f := by
  intro x y hx hy
  by_contra he
  obtain ⟨i,hi,hj,hk⟩ := h x y _ hx hy he
  simp [joinC,hi,hj] at hk

lemma Free.white_zero {f : Cube ι → ℝ} (h : Free f) : f white = 0 := by
  by_contra he
  exact he (by simpa using h _ _ he he)

variable [DecidableEq ι] [Fintype ι]

lemma sum_shift (v : Cube ι) (g : Cube ι → ℝ) : ∑ x, g (x ⊞ v) = ∑ x, g x :=
  Equiv.sum_comp (shift v) g

omit [DecidableEq ι] in
theorem chi_join (s x y : Cube ι) : chi s (x ⊞ y) = chi s x * chi s y := by
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold joinC
  cases s i <;> cases x i <;> cases y i <;> simp [sg]

lemma inversion (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, raw f s * chi s x = f x * size ι := by
  simp only [raw,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [← mul_sum,orth]

def edge (f g : Cube ι → ℝ) : ℝ := ∑ x, ∑ y, f (x ⊞ y) * g x * g y

lemma raw_edge (f g : Cube ι → ℝ) :
    ∑ s, raw f s * (raw g s)^2 = edge f g * size ι := by
  have h (s : Cube ι) : raw g s = ∑ x, g x * chi s x := rfl
  simp only [sq,h,sum_mul,mul_sum]
  rw [sum_comm]
  unfold edge
  simp only [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  calc
    _ = (∑ s, raw f s * chi s (x ⊞ y)) * (g x * g y) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro s _
      rw [chi_join]
      ring
    _ = _ := by rw [inversion]; ring

end Daykin
