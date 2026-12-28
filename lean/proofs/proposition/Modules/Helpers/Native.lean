import Helpers.DCalc

/- Only the score inequalities remain here. -/
namespace Six
def checkReps := verifyReps (List.finRange 539)
class Evidence : Prop where
  scores_verified : checkReps = true
end Six
