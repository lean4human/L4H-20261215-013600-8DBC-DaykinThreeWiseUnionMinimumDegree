import Helpers.AllRows
import Helpers.BillSound
import Helpers.ScoreCeiling
import Helpers.Native

namespace Six

/-- Every representative satisfies the original score and energy tests. -/
theorem checked_scores : verifyReps (List.finRange 539) = true := by
  apply verifyReps_of_ceiling
  intro i
  rw [← net_score]
  exact allRows i

theorem evidenceChecked : Evidence := ⟨checked_scores⟩

end Six
