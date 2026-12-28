import Helpers.PackHash
open Finset
namespace Six

def inLine (a b : V) : Nat :=
  1 + 1024 ^ a.val + 1024 ^ b.val + 1024 ^ (a ⊹ b).val

def pickMask (a b : V) (r : Nat) : Nat :=
  let u := r + (r % 1024 + 128) * laneOnes
  (((u ^^^ (u - laneOnes)) &&& (256 * (laneOnes - inLine a b))) / 256)

lemma inLine_eq (a b : V) (h : Valid a b) :
    laneOnes - inLine a b = pack (fun c => if outside a b c then 1 else 0) := by
  have atom (x : V) :
      1024 ^ x.val = pack (fun c => if c = x then 1 else 0) := by
    simp [pack]
  have hd : a ⊹ b ≠ 0 := by
    intro he
    have := plus_cancel a b
    rw [he, zero_plus] at this
    exact h.2.2 this.symm
  have ha : a ⊹ b ≠ a := by
    intro he
    have := plus_cancel b a
    rw [plus_comm b a,he,plus_self] at this
    exact h.2.1 this.symm
  have hb : a ⊹ b ≠ b := by
    intro he
    have := plus_cancel a b
    rw [he,plus_self] at this
    exact h.1 this.symm
  have e0 : 1 = pack (fun c => if c = 0 then 1 else 0) := atom 0
  suffices h1 : inLine a b + pack (fun c => if outside a b c then 1 else 0) = laneOnes by
    rw [← h1, Nat.add_sub_cancel_left]
  unfold inLine
  nth_rw 1 [e0]
  rw [atom,atom,atom,pack_add,pack_add,pack_add,pack_add,laneOnes_eq]
  apply congrArg pack
  funext c
  simp only [outside, Bool.and_eq_true,bne_iff_ne]
  by_cases h0 : c = 0
  · subst c; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm hd]
  by_cases h1 : c = a
  · subst c; simp [h0,h.2.2,Ne.symm ha]
  by_cases h2 : c = b
  · subst c; simp [h0,h1,Ne.symm hb]
  by_cases h3 : c = a ⊹ b <;> simp [h0,h1,h2,h3,hd,ha,hb]

lemma testPick (r t : Int) (hr : -64 ≤ r ∧ r ≤ 64) (ht : -64 ≤ t ∧ t ≤ 64) (o : Bool) :
    (((r+64).toNat + ((t+64).toNat + 128)) ^^^
      ((r+64).toNat + ((t+64).toNat + 127))) &&& (256 * (if o then 1 else 0)) =
    256 * (if o && r == -t then 1 else 0) := by
  cases o
  · simp
  simp only [ite_true, Bool.true_and, Nat.mul_one, beq_iff_eq]
  rw [mask8,Nat.testBit_xor,test8 _ (by omega),test8 _ (by omega)]
  by_cases hh : r = -t
  · rw [ite_eq_left hh, decide_eq_true (by omega), decide_eq_false (by omega)]
    rfl
  by_cases hl : r < -t
  · rw [ite_eq_right hh, decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl
  rw [ite_eq_right hh, decide_eq_true (by omega), decide_eq_true (by omega)]
  rfl

def picked (a b : V) (r : V → Int) := univ.filter (fun c => outside a b c && r c == -r 0)
def pword (s : Finset V) := ∑ c ∈ s, (1024:Nat)^c.val

lemma pickMask_eq (a b : V) (h : Valid a b) (R : V → Int) (hr : ∀ c, -64 ≤ R c ∧ R c ≤ 64) :
    pickMask a b (packI R) = pword (picked a b R) := by
  have h₁ (i : V) : (R i + 64).toNat + ((R 0 + 64).toNat + 128) < 1024 := by
    have := hr i; have := hr 0; omega
  have h₂ (i : V) : (R i + 64).toNat + ((R 0 + 64).toNat + 127) < 1024 := by
    have := hr i; have := hr 0; omega
  have h₃ (i : V) := Nat.xor_lt_two_pow (n:=10) (h₁ i) (h₂ i)
  have h₄ (i : V) : 256 * (if outside a b i then 1 else 0) < 1024 := by split <;> decide
  have e (x t : Nat) : x + (t + 128) * laneOnes - laneOnes = x + (t + 127) * laneOnes := by
    rw [show t+128=t+127+1 by omega, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc,
      Nat.add_sub_cancel]
  simp only [pickMask,packI_mod R hr, e, inLine_eq a b h]
  simp only [pack_mul 256, packI, lanes_eq, pack_add]
  rw [pack_xor _ _ h₁ h₂,pack_and _ _ h₃ h₄]
  simp only [fun i => testPick (R i) (R 0) (hr i) (hr 0) (outside a b i)]
  rw [← pack_mul, Nat.mul_div_cancel_left _ (by decide)]
  simp [pack,pword,picked,sum_filter]
end Six
