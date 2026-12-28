import Helpers.Rows
import Helpers.OrbitData
import Helpers.DCalc

/-! Interpreting the executable four-way Walsh transform and the two integers
    attached to each ordered pair of independent forms. -/


open Finset
namespace Six

def ind (B : Mark) (v : V) : ℤ := if B v then 1 else 0
def part (S : Mark) (B : Mark) (c : V) :=
  ∑ v, if S v then ind B v * sgn c v else 0

def snap (a b : V) (B : Mark) (c : V) : Four :=
  ⟨part (root a b) B c, part (first a b) B c,
   part (second a b) B c, part (third a b) B c⟩

def scoreAt (a b : V) (T : V → Four) : Tally :=
  combine (profile (fun c => (T c).r) (fun c => (T c).x))
    (profile (fun c => (T c).r) (fun c => (T c).y))
    (T 0).y (T 0).z
    (∑ c, (signedPart a b T c).1) (∑ c, (signedPart a b T c).2)

def localMark (a b : V) (B : Mark) : Tally :=
  if Valid a b then scoreAt a b (snap a b B) else (0,0)
def score (B : Mark) : ℤ := ∑ a, ∑ b, (localMark a b B).1
def energy (B : Mark) : ℤ := ∑ a, ∑ b, (localMark a b B).2

theorem sumV_eq (f : V → ℤ) : sumV f = ∑ x, f x := by
  simpa only [sumV, List.toFinset_finRange] using
    (List.sum_toFinset f (List.nodup_finRange 64)).symm

theorem collectV_eq (f : V → Tally) :
    collectV f = (∑ v, (f v).1, ∑ v, (f v).2) := by
  simp only [collectV,List.map_map,← sumV_eq]
  rfl

theorem fastPop_eq (B : Mark) : fastPop B = pop B := by
  unfold fastPop pop
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem wal_eq (B : Mark) (c : V) :
    wal B c = ∑ v, ind B v * sgn c v := by
  simp [wal, sumV_eq, ind, ite_mul]

theorem sgn_add_left (c a v : V) : sgn (c ⊹ a) v = sgn c v * sgn a v := by
  rw [sgn_comm,sgn_add,sgn_comm v c,sgn_comm v a]

lemma partition_rule (p q : Bool) (a b : V) :
    ∀ v : V, (if bit a v == p && bit b v == q then (4:ℤ) else 0) =
      1+(if p then -1 else 1)*sgn a v+(if q then -1 else 1)*sgn b v+
      (if p == q then 1 else -1)*sgn a v*sgn b v := by
  intro v
  unfold sgn
  cases p <;> cases q <;> cases bit a v <;> cases bit b v <;> decide

lemma four_part (B : Mark) (a b c : V) (p q : Bool) :
    4 * part (fun v => bit a v == p && bit b v == q) B c =
    wal B c + (if p then -1 else 1) * wal B (c ⊹ a) +
    (if q then -1 else 1) * wal B (c ⊹ b) +
    (if p == q then 1 else -1) * wal B (c ⊹ (a ⊹ b)) := by
  simp only [part, wal_eq, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [sgn_add_left]
  have hh := congrArg (fun z : ℤ => z * (ind B v * sgn c v)) (partition_rule p q a b v)
  simp only [ite_mul,zero_mul,mul_ite,mul_zero] at hh ⊢
  exact hh.trans (by cases p <;> cases q <;> simp <;> ring)

lemma block_eq (B : Mark) (a b c : V) : block (wal B) a b c = snap a b B c := by
  have r := four_part B a b c false false
  have x := four_part B a b c true false
  have y := four_part B a b c false true
  have z := four_part B a b c true true
  simp at r x y z
  simp only [block, snap, sub_eq_add_neg]
  rw [← r, ← x, ← y, ← z]
  simp only [Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
  rfl

lemma profile_fast (T : V → Four) (side : Four → ℤ) :
    fastProfile T side = profile (fun c => (T c).r) (fun c => side (T c)) := by
  simp only [fastProfile, profile, profile2, sumV_eq]

lemma table_block (B : Mark) (a b : V) : table (block (wal B) a b) = snap a b B := by
  funext c
  rw [table_apply, block_eq]

lemma local_eq (B : Mark) (a b : V) : fastLocal (wal B) a b = localMark a b B := by
  have hb : block (wal B) a b = snap a b B := funext (block_eq B a b)
  simp only [fastLocal, localMark, withTable_eq, hb, profile_fast, collectV_eq, scoreAt]

theorem total_eq (B : Mark) : fastTotal B = (score B,energy B) := by
  simp only [fastTotal, withTable_eq, collectV_eq, local_eq, score, energy]

end Six
