import Helpers.WordErase
open Finset
namespace Six

abbrev Stats := Int × Int × Int × Int
def item (x y z : Int) : Stats := (x*y*z, x*x, y*y, z*z)

def gather (x y z : Nat) : Nat → Nat → Stats
  | 0, _ => 0
  | n+1, m =>
    if m == 0 then 0 else
      let q := dropLow m
      let d := m-q
      item (readLane x d) (readLane y d) (readLane z d) + gather x y z n q

lemma gather_eq (X Y Z : V → Int)
    (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64)
    (hy : ∀ i, -64 ≤ Y i ∧ Y i ≤ 64)
    (hz : ∀ i, -64 ≤ Z i ∧ Z i ≤ 64)
    (n : Nat) (s : Finset V) (hs : s.card ≤ n) :
    gather (packI X) (packI Y) (packI Z) n (pword s) = ∑ i ∈ s, item (X i) (Y i) (Z i) := by
  induction n generalizing s with
  | zero =>
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp [gather]
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with he | he
    · subst s; simp [gather,pword]
    obtain ⟨i,hi,hq,hd⟩ := pword_step s he
    have h0 : pword s ≠ 0 := by rw [hd]; exact Nat.ne_of_gt (by positivity)
    have h1 : pword s - dropLow (pword s) = 1024^i.val := by rw [hq,hd,Nat.add_sub_cancel]
    rw [gather, if_neg (by simpa using h0)]
    dsimp only
    rw [h1,hq,readLane_eq X hx,readLane_eq Y hy,readLane_eq Z hz,
      ih (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)]
    exact add_sum_erase s (fun u => item (X u) (Y u) (Z u)) hi

def signedStats (a b : V) (r x y z : Nat) := gather x y z 64 (pickMask a b r)

lemma signedStats_eq (a b : V) (h : Valid a b) (R X Y Z : V → Int)
    (hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64)
    (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64)
    (hy : ∀ i, -64 ≤ Y i ∧ Y i ≤ 64)
    (hz : ∀ i, -64 ≤ Z i ∧ Z i ≤ 64) :
    signedStats a b (packI R) (packI X) (packI Y) (packI Z) =
      ∑ i ∈ picked a b R, item (X i) (Y i) (Z i) := by
  unfold signedStats
  rw [pickMask_eq a b h R hr]
  exact gather_eq X Y Z hx hy hz _ _ (by simpa [V] using card_le_univ (picked a b R))
end Six
