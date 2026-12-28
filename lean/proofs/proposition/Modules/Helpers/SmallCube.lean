import Helpers.Degree
import Helpers.DData

/-! The six-dimensional vector space. Characters are indexed by six-bit words.
    All finite facts in this file concern at most three words at a time. -/



open Finset
namespace Six

def cap (B : Mark) : Prop := ∀ x y, B x = true → B y = true → B (x ⊹ y) = false
instance (B : Mark) : Decidable (cap B) := by unfold cap; infer_instance

def pop (B : Mark) : Nat := ∑ x, if B x then 1 else 0
def count (B : Mark) : ℤ := ∑ x, if B x then 1 else 0


/- Referee variant. Use algebra of natural-number bits and exact kernel
reduction for small finite statements. No compiler-evaluation tactic. -/
lemma val_plus (a b : V) : (a ⊹ b).val = a.val ^^^ b.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n:=6) a.isLt b.isLt)

theorem plus_comm : ∀ a b : V, a ⊹ b = b ⊹ a := by
  intro a b
  apply Fin.ext
  simp only [val_plus, Nat.xor_comm]
theorem plus_assoc : ∀ a b c : V, a ⊹ b ⊹ c = a ⊹ (b ⊹ c) := by
  intro a b c
  apply Fin.ext
  simp only [val_plus, Nat.xor_assoc]
@[simp] theorem plus_zero : ∀ a : V, a ⊹ 0 = a := by
  intro a
  apply Fin.ext
  simp [val_plus]
@[simp] theorem zero_plus : ∀ a : V, 0 ⊹ a = a := by
  intro a
  rw [plus_comm,plus_zero]
@[simp] theorem plus_self : ∀ a : V, a ⊹ a = 0 := by
  intro a
  apply Fin.ext
  simp [val_plus]

lemma lowBit_eq (x : ℕ) : (x % 2 == 1) = x.testBit 0 := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.testBit_zero]

private theorem reorder (a b c d e f p q r s t u : Bool) :
    ((a ^^ p) ^^ (b ^^ q) ^^ (c ^^ r) ^^ (d ^^ s) ^^ (e ^^ t) ^^ (f ^^ u)) =
    ((a ^^ b ^^ c ^^ d ^^ e ^^ f) ^^ (p ^^ q ^^ r ^^ s ^^ t ^^ u)) := by
  have step : ∀ i j k l : Bool, ((i ^^ j) ^^ (k ^^ l)) = ((i ^^ k) ^^ (j ^^ l)) := by decide
  rw [step a p b q,step _ _ c r,step _ _ d s,step _ _ e t,step _ _ f u]

theorem bit_add : ∀ a b c : V, bit a (b ⊹ c) = xor (bit a b) (bit a c) := by
  intro a b c
  unfold bit
  simp only [val_plus,Nat.and_xor_distrib_left,lowBit_eq,Nat.testBit_xor,
    Nat.testBit_shiftRight]
  exact reorder _ _ _ _ _ _ _ _ _ _ _ _

theorem bit_comm : ∀ a b : V, bit a b = bit b a := by
  intro a b
  unfold bit
  rw [Nat.and_comm]
@[simp] theorem bit_zero : ∀ a : V, bit a 0 = false := by decide +kernel
@[simp] theorem zero_bit : ∀ a : V, bit 0 a = false := by
  intro a
  rw [bit_comm,bit_zero]
theorem sgn_comm : ∀ a b : V, sgn a b = sgn b a := by
  intro a b
  unfold sgn
  rw [bit_comm]
theorem sgn_add : ∀ a b c : V, sgn a (b ⊹ c) = sgn a b * sgn a c := by
  intro a b c
  unfold sgn
  rw [bit_add]
  cases bit a b <;> cases bit a c <;> decide
@[simp] theorem sgn_zero : ∀ a : V, sgn 0 a = 1 := by simp [sgn]
@[simp] theorem sgn_sq : ∀ a b : V, sgn a b * sgn a b = 1 := by
  intro a b
  unfold sgn
  split <;> norm_num
@[simp] theorem sgn_abs : ∀ a b : V, |sgn a b| = 1 := by
  intro a b
  unfold sgn
  split <;> norm_num

def translate (w : V) : V ≃ V where
  toFun x := x ⊹ w
  invFun x := x ⊹ w
  left_inv x := by simp [plus_assoc]
  right_inv x := by simp [plus_assoc]

theorem plus_cancel (x y : V) : x ⊹ y ⊹ y = x := by simp [plus_assoc]


private lemma nonzero_bit : ∀ a : V, a ≠ 0 → ∃ x, bit a x = true := by decide +kernel

private lemma nonzero_pair {a b : V} (h : a ≠ b) : a ⊹ b ≠ 0 := by
  intro e
  apply h
  rw [← plus_cancel a b,e,zero_plus]

theorem bit_separate : ∀ a b : V, (∀ v : V, bit a v = bit b v) → a = b := by
  intro a b hab
  by_contra ne
  obtain ⟨x,hx⟩ := nonzero_bit _ (nonzero_pair ne)
  rw [bit_comm,bit_add,bit_comm x a,bit_comm x b,hab] at hx
  cases bit b x <;> simp_all

private lemma balanced {a : V} (ha : a ≠ 0) : ∑ v, sgn a v = 0 := by
  obtain ⟨u,hu⟩ := nonzero_bit a ha
  have e := Equiv.sum_comp (translate u) (sgn a)
  have h : sgn a u = -1 := by simp [sgn,hu]
  change (∑ v, sgn a (v ⊹ u)) = _ at e
  simp only [sgn_add, h, mul_neg, mul_one, sum_neg_distrib] at e
  omega

private lemma mul_sgn (a b v : V) : sgn (a ⊹ b) v = sgn a v * sgn b v := by
  rw [sgn_comm,sgn_add,sgn_comm v a,sgn_comm v b]

theorem third_size :
    ∀ a b, Valid a b → (∑ v, if third a b v then (1:ℤ) else 0) = 16 := by
  rintro a b ⟨ha,hb,hn⟩
  have h (v : V) : 4 * (if third a b v then (1:ℤ) else 0) =
      1 - sgn a v - sgn b v + sgn (a ⊹ b) v := by
    rw [mul_sgn]
    unfold third sgn
    cases bit a v <;> cases bit b v <;> decide
  have e := sum_congr (s₁ := univ) rfl (fun v _ => h v)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,balanced ha,balanced hb,
    balanced (nonzero_pair hn),sum_const,card_univ,Fintype.card_fin] at e
  norm_num at e ⊢
  omega

theorem second_size :
    ∀ a b, Valid a b → (∑ v, if second a b v then (1:ℤ) else 0) = 16 := by
  rintro a b ⟨ha,hb,hn⟩
  have h (v : V) : 4 * (if second a b v then (1:ℤ) else 0) =
      1 + sgn a v - sgn b v - sgn (a ⊹ b) v := by
    rw [mul_sgn]
    unfold second sgn
    cases bit a v <;> cases bit b v <;> decide
  have e := sum_congr (s₁ := univ) rfl (fun v _ => h v)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,balanced ha,balanced hb,
    balanced (nonzero_pair hn),sum_const,card_univ,Fintype.card_fin] at e
  norm_num at e ⊢
  omega

theorem third_nonempty : ∀ a b, Valid a b → ∃ v, third a b v = true := by
  intro a b h
  by_contra! he
  have H := third_size a b h
  simp [he] at H
theorem pair_pop : ∀ (i j k : Bool),
    pop (fun v => if bit 1 v then (if bit 2 v then k else i) else (if bit 2 v then j else false)) =
      (if i then 16 else 0) + (if j then 16 else 0) + (if k then 16 else 0) := by
  decide +kernel

theorem first_second {a b w : V} (hw : third a b w = true) (v : V) :
    second a b (v ⊹ w) = first a b v := by
  obtain ⟨h,k⟩ := Bool.and_eq_true _ _ |>.mp hw
  simp [second, first, bit_add, h, k]


theorem count_pop (B : Mark) : count B = pop B := by
  simp [count, pop]

end Six
