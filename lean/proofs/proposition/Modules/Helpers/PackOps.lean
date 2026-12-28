import Helpers.Action
open Finset
namespace Six

def pack (f : V → Nat) : Nat := ∑ i : V, f i * 1024 ^ i.val
def packI (f : V → Int) : Nat := pack (fun i => (f i + 64).toNat)
def laneOnes : Nat := (1024 ^ 64 - 1) / 1023

lemma pack_add (f g : V → Nat) : pack f + pack g = pack (fun i => f i + g i) := by
  simp only [pack, add_mul, sum_add_distrib]

lemma pack_mul (k : Nat) (f : V → Nat) : k * pack f = pack (fun i => k * f i) := by
  simp only [pack, mul_sum, Nat.mul_assoc]

lemma pack_mod (f : V → Nat) : pack f % 1023 = (∑ i, f i) % 1023 := by
  have hp (k : Nat) : 1024 ^ k % 1023 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have aux (s : Finset V) : (∑ i ∈ s, f i * 1024 ^ i.val) % 1023 = (∑ i ∈ s, f i) % 1023 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s h ih =>
      rw [sum_insert h, sum_insert h, Nat.add_mod, Nat.mul_mod, hp, Nat.mul_one, Nat.mod_mod,
        ih, ← Nat.add_mod]
  exact aux univ

def packTail (f : V → Nat) (n : Nat) : Nat :=
  ∑ i : V, if n ≤ i.val then f i * 1024 ^ (i.val - n) else 0

lemma packTail_zero (f : V → Nat) : packTail f 0 = pack f := by
  simp [packTail, pack]

lemma packTail_end (f : V → Nat) {n : Nat} (h : 64 ≤ n) : packTail f n = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (by omega)

lemma packTail_step (f : V → Nat) {n : Nat} (h : n < 64) :
    packTail f n = 2^10 * packTail f (n+1) + f ⟨n,h⟩ := by
  have one : f ⟨n,h⟩ = ∑ i : V, if i = ⟨n,h⟩ then f i else 0 := by simp
  rw [one]
  simp only [packTail, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val = n
  · rw [ite_eq_left (by omega : n ≤ i.val), ite_eq_right (by omega : ¬n+1 ≤ i.val),
        ite_eq_left (Fin.ext hi : i = ⟨n,h⟩)]
    simp [hi]
  rw [ite_eq_right (by intro hh; apply hi; exact congrArg Fin.val hh : i ≠ ⟨n,h⟩)]
  by_cases lt : n+1 ≤ i.val
  · rw [ite_eq_left lt,ite_eq_left (by omega : n ≤ i.val),Nat.add_zero,
        show i.val - n = (i.val - (n+1))+1 by omega, Nat.pow_succ]
    change _ * (_ * 1024) = 1024 * _
    rw [← Nat.mul_assoc, Nat.mul_comm _ 1024]
  · rw [ite_eq_right lt, ite_eq_right (by omega : ¬n ≤ i.val)]
    simp

lemma laneOnes_eq : laneOnes = pack (fun _ => 1) := by
  let f : V → Nat := fun _ => 1
  have step (m n : Nat) (h : n + m = 64) :
      1024 ^ m = 1023 * packTail f n + 1 := by
    induction m generalizing n with
    | zero =>
      rw [packTail_end f (by omega)]
      rfl
    | succ m ih =>
      rw [packTail_step f (by omega : n < 64), Nat.pow_succ, ih (n+1) (by omega)]
      change (1023 * packTail f (n + 1) + 1) * 1024 =
        1023 * (1024 * packTail f (n + 1) + 1) + 1
      omega
  unfold laneOnes
  rw [step 64 0 rfl, packTail_zero, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

lemma lanes_eq (k : Nat) : k * laneOnes = pack (fun _ => k) := by
  rw [laneOnes_eq, pack_mul]
  simp only [Nat.mul_one]

lemma packTail_bit (f : V → Nat) (hf : ∀ i, f i < 1024)
    (q j : Nat) (hj : j < 10) (n : Nat) :
    (packTail f n).testBit (10*q+j) =
      if h : n+q < 64 then (f ⟨n+q,h⟩).testBit j else false := by
  induction q generalizing n with
  | zero =>
    by_cases hn : n < 64
    · rw [packTail_step f hn, Nat.testBit_two_pow_mul_add _ (hf _) _]
      simp [hj,hn]
    · rw [packTail_end f (by omega)]
      simp [hn]
  | succ q ih =>
    by_cases hn : n < 64
    · rw [packTail_step f hn, Nat.testBit_two_pow_mul_add _ (hf _) _,
        ite_eq_right (by omega : ¬10*(q+1)+j < 10), show 10*(q+1)+j-10 = 10*q+j by omega, ih]
      simp only [show n+1+q=n+(q+1) by omega]
    · rw [packTail_end f (by omega), dite_eq_right (by omega : ¬n+(q+1) < 64)]
      simp

lemma pack_bit (f : V → Nat) (hf : ∀ i, f i < 1024) (j : Nat) :
    (pack f).testBit j =
      if h : j/10 < 64 then (f ⟨j/10,h⟩).testBit (j%10) else false := by
  have h := packTail_bit f hf (j/10) (j%10) (by omega) 0
  rw [show 10*(j/10)+j%10=j by omega,packTail_zero] at h
  simpa only [Nat.zero_add] using h

lemma pack_and (f g : V → Nat) (hf : ∀ i, f i < 1024) (hg : ∀ i, g i < 1024) :
    pack f &&& pack g = pack (fun i => f i &&& g i) := by
  have hh : ∀ i, f i &&& g i < 1024 := fun i => Nat.and_lt_two_pow (n:=10) _ (hg i)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,pack_bit f hf,pack_bit g hg,pack_bit _ hh]
  split <;> simp [Nat.testBit_and]

lemma pack_xor (f g : V → Nat) (hf : ∀ i, f i < 1024) (hg : ∀ i, g i < 1024) :
    pack f ^^^ pack g = pack (fun i => f i ^^^ g i) := by
  have hh : ∀ i, f i ^^^ g i < 1024 := fun i => Nat.xor_lt_two_pow (n:=10) (hf i) (hg i)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,pack_bit f hf,pack_bit g hg,pack_bit _ hh]
  split <;> simp [Nat.testBit_xor]

lemma pack_zero_digit (f : V → Nat) (hf : ∀ i, f i < 1024) :
    pack f % 1024 = f 0 := by
  rw [← packTail_zero, packTail_step f (by decide : 0 < 64), Nat.add_comm,
    show (2 : Nat) ^ 10 = 1024 by decide, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (hf 0)

end Six
