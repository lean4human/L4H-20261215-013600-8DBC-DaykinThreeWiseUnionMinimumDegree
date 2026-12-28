import Helpers.OrbitData
import Helpers.Native
import Helpers.Transition
namespace Six
theorem vacant : ∀ x, reprB 0 x = false := by decide +kernel
variable [Six.Evidence]
theorem rep_pass (i : Idx) : passed (reprB i) = true := by
  have H := Evidence.scores_verified
  simp only [checkReps, verifyReps, List.all_eq_true, List.mem_finRange, forall_const] at H
  exact H i

end Six
