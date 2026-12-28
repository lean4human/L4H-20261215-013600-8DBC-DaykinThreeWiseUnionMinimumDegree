import Helpers.OrbitCheck
/-! Deleting a point reduces the universal statement about subsets of V to
    the explicit extension records. -/
open Finset

namespace Six


lemma covered (B : Mark) (hB : cap B) :
    ∃ i : Idx, ∃ P : Change, ∀ v, B v = reprB i (P.point v) := by
  by_cases hh : ∃ v, B v = true
  · obtain ⟨x,hx⟩ := hh
    let A : Mark := fun v => if v = x then false else B v
    have ha : ∀ v, A v = true → B v = true := by
      intro v hv
      by_cases he : v = x
      · exact he.symm ▸ hx
      · simpa [A,he] using hv
    have hc : cap A := by
      intro u v hu hv
      have he := hB u v (ha u hu) (ha v hv)
      simp [A, he]
    have hp : pop A < pop B := by
      unfold pop
      apply sum_lt_sum
      · intro t _
        by_cases h : A t = true
        · simp [h,ha t h]
        · simp [h]
      · exact ⟨x,mem_univ x,by simp [A,hx]⟩
    obtain ⟨i,P,hP⟩ := covered A hc
    have ok := can_add P hB hx hP (fun v => rfl)
    let z := P.point x
    obtain ⟨j,Q,hQ⟩ := transitions i z ok
    refine ⟨j,thenChange P Q,?_⟩
    intro v
    change B v = reprB (j) (Q.point (P.point v))
    rw [← hQ]
    by_cases he : v = x
    · simp [he, addMark,z,hx]
    · simpa [addMark,z,he,A] using hP v
  · refine ⟨0,ident,fun v => ?_⟩
    rw [vacant]
    cases hy : B v with
    | false => rfl
    | true => exact False.elim (hh ⟨v,hy⟩)
termination_by pop B
decreasing_by exact hp


end Six
