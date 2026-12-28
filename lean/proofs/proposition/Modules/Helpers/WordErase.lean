import Helpers.PickMask
open Finset
namespace Six

lemma tail_div (f : V → Nat) (hf : ∀ i, f i < 1024) (n : Nat) (hn : n ≤ 64) :
    pack f / 1024^n = packTail f n := by
  induction n with
  | zero => simp [packTail_zero]
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega),
        packTail_step f (by omega : n < 64), Nat.add_comm]
    change (_ + 1024 * _) / 1024 = _
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hf _), Nat.zero_add]

def readLane (x d : Nat) : Int := ((x / d % 1024 : Nat) : Int) - 64

lemma readLane_eq (X : V → Int) (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64) (i : V) :
    readLane (packI X) (1024^i.val) = X i := by
  have hv (j : V) : (X j + 64).toNat < 1024 := by have := hx j; omega
  unfold readLane packI
  rw [tail_div _ hv _ i.isLt.le, packTail_step _ i.isLt, Nat.add_comm]
  change ((((X i + 64).toNat + 1024 * _) % 1024 : Nat) : Int) - 64 = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hv _)]
  have := hx i
  omega

lemma remove_low (m t : Nat) :
    let n := 2 ^ m + 2 ^ (m+1) * t
    n &&& (n-1) = 2 ^ (m+1) * t := by
  dsimp
  have ht : (2:Nat)^m < 2^(m+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp := Nat.two_pow_pos m
  rw [Nat.add_comm, Nat.add_sub_assoc hp]
  apply Nat.eq_of_testBit_eq
  intro j
  have e : ((2:Nat)^(m+1)*t).testBit j =
      if j < m+1 then false else t.testBit (j-(m+1)) := by
    simpa using Nat.testBit_two_pow_mul_add t (b:=0) (Nat.two_pow_pos (m+1)) j
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add t ht j,
    Nat.testBit_two_pow_mul_add t (by omega : 2^m-1 < 2^(m+1)) j, e]
  split
  · rw [Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hh : m=j <;> simp [hh]
  · simp

def dropLow (n : Nat) := n &&& (n - 1)
lemma pword_step (s : Finset V) (hs : s.Nonempty) :
    ∃ i ∈ s, dropLow (pword s) = pword (s.erase i) ∧
      pword s = 1024^i.val + pword (s.erase i) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s (fun x => x.val) hs
  have hp : pword s = 1024^i.val + pword (s.erase i) :=
    (add_sum_erase s (fun c : V => (1024:Nat) ^ c.val) hi).symm
  have dv : 2 ^ (10*i.val+1) ∣ pword (s.erase i) := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := mem_erase.mp hj
    have := hmin j hj'.2
    rw [show (1024:Nat) = 2^10 by decide,← Nat.pow_mul]
    apply Nat.pow_dvd_pow
    have hne : j.val ≠ i.val := fun e => hj'.1 (Fin.ext e)
    omega
  refine ⟨i,hi,?_,hp⟩
  obtain ⟨t,ht⟩ := dv
  rw [hp,ht,show (1024:Nat) = 2^10 by decide,← Nat.pow_mul]
  exact remove_low _ _
end Six
