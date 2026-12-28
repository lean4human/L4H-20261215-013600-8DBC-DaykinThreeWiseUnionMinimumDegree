import Helpers.ZeroEnergy
namespace Six

def scoreCeiling (i : Idx) : Int :=
  if i = 0 ∨ i = 10 ∨ i = 38 ∨ i = 527 ∨ i = 533 ∨ i = 538 then 0 else -1

theorem passed_of_ceiling (i : Idx) (h : score (reprB i) ≤ scoreCeiling i) :
    passed (reprB i) = true := by
  unfold scoreCeiling at h
  split at h
  · rename_i he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact passed_0 h
    · exact passed_10 h
    · exact passed_38 h
    · exact passed_527 h
    · exact passed_533 h
    · exact passed_538 h
  · exact passed_of_score_neg _ (by omega)

theorem verifyReps_of_ceiling
    (hs : ∀ i : Idx, score (reprB i) ≤ scoreCeiling i) :
    verifyReps (List.finRange 539) = true :=
  List.all_eq_true.mpr (fun i _ => passed_of_ceiling i (hs i))

end Six
