import Helpers.PackHash
import Helpers.PackedGram
namespace Six
open Finset
abbrev profile := profile2
lemma profile_eq {R X R' X' : V → ℤ} (P : Change)
    (hR : ∀ a, R (P.form a) = R' a) (hX : ∀ a, X (P.form a) = X' a) :
    profile R X = profile R' X' := by
  have h : X 0 = X' 0 := by simpa using hX 0
  have ht : R 0 = R' 0 := by simpa using hR 0
  unfold profile profile2
  rw [h,ht,← Equiv.sum_comp P.form (fun c => momentCode2 (R c) (X c))]
  simp_rw [hR,hX]

end Six
