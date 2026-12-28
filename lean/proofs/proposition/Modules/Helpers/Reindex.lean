import Helpers.Slices6

/-! The integer score is invariant under simultaneous linear changes of
    points and their dual characters. -/
open Finset


namespace Six

section
variable {B C : Mark} (P : Change) (h : ∀ t, B t = C (P.point t))
include h
lemma wal_change (a : V) : wal B (P.form a) = wal C a := by
  simp only [wal_eq]
  refine Fintype.sum_equiv P.point _ _ (fun x => ?_)
  simp [ind,h,P.sign]

lemma snap_change (a b c : V) :
    snap (P.form a) (P.form b) B (P.form c) = snap a b C c := by
  rw [← block_eq, ← block_eq]
  simp only [block, ← P.add_form, wal_change P h]

lemma out_change (a b c : V) :
    signedPart (P.form a) (P.form b) (snap (P.form a) (P.form b) B) (P.form c) =
    signedPart a b (snap a b C) c := by
  have hh := snap_change P h a b 0
  rw [P.zero_form] at hh
  simp only [signedPart,snap_change P h,hh,P.out]

lemma local_change (a b : V) :
    localMark (P.form a) (P.form b) B = localMark a b C := by
  have hh := snap_change P h a b 0
  rw [P.zero_form] at hh
  let T := snap (P.form a) (P.form b) B
  let S := snap a b C
  have e1 : profile (fun c => (T c).r) (fun c => (T c).x) =
      profile (fun c => (S c).r) (fun c => (S c).x) :=
    profile_eq P (fun c => congrArg Four.r (snap_change P h a b c))
      (fun c => congrArg Four.x (snap_change P h a b c))
  have e2 : profile (fun c => (T c).r) (fun c => (T c).y) =
      profile (fun c => (S c).r) (fun c => (S c).y) :=
    profile_eq P (fun c => congrArg Four.r (snap_change P h a b c))
      (fun c => congrArg Four.y (snap_change P h a b c))
  have e3 : (∑ c, (signedPart (P.form a) (P.form b) T c).1) =
      ∑ c, (signedPart a b S c).1 := by
    rw [← Equiv.sum_comp P.form (fun c => (signedPart (P.form a) (P.form b) T c).1)]
    exact sum_congr rfl fun c _ => congrArg Prod.fst (out_change P h a b c)
  have e4 : (∑ c, (signedPart (P.form a) (P.form b) T c).2) =
      ∑ c, (signedPart a b S c).2 := by
    rw [← Equiv.sum_comp P.form (fun c => (signedPart (P.form a) (P.form b) T c).2)]
    exact sum_congr rfl fun c _ => congrArg Prod.snd (out_change P h a b c)
  change (if Valid (P.form a) (P.form b) then scoreAt (P.form a) (P.form b) T else (0,0)) =
    (if Valid a b then scoreAt a b S else (0,0))
  change T 0 = S 0 at hh
  simp only [P.valid,scoreAt,e1,e2,e3,e4,hh]

lemma score_change : score B = score C := by
  unfold score
  rw [← Equiv.sum_comp P.form (fun a => ∑ b, (localMark a b B).1)]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp P.form (fun b => (localMark (P.form a) b B).1)]
  simp_rw [local_change P h]

lemma energy_change : energy B = energy C := by
  unfold energy
  rw [← Equiv.sum_comp P.form (fun a => ∑ b, (localMark a b B).2)]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp P.form (fun b => (localMark (P.form a) b B).2)]
  simp_rw [local_change P h]
end
end Six
