import Helpers.Slices6
open Finset
namespace Six

lemma inner_diag_nn (rows : List Row) (k : Key) : 0 ≤ inner rows k k := by
  induction rows with
  | nil => simp [inner]
  | cons row rows ih =>
    change 0 ≤ ((row :: rows).map (fun r => (r.weight : Int) * r.value k * r.value k)).sum
    rw [List.map_cons,List.sum_cons,mul_assoc]
    exact add_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _)) ih

lemma signedPart_nn (a b : V) (T : V → Four) (c : V) :
    0 ≤ (signedPart a b T c).2 := by
  simp only [signedPart]
  split
  · exact mul_self_nonneg _
  · exact le_rfl

lemma combine_nn (k l : Key) (sy sz sumXYZ sumXX : Int) (hp : 0 ≤ sumXX) :
    0 ≤ (combine k l sy sz sumXYZ sumXX).2 := by
  change 0 ≤ 4 * plG k k + sumXX * snG k k
  rw [plG_eq,snG_eq]
  exact add_nonneg (mul_nonneg (by decide) (inner_diag_nn _ _))
    (mul_nonneg hp (inner_diag_nn _ _))

lemma local_energy_nn (a b : V) (B : Mark) : 0 ≤ (localMark a b B).2 := by
  unfold localMark
  split
  · unfold scoreAt
    apply combine_nn
    exact sum_nonneg (fun c _ => signedPart_nn _ _ _ c)
  · exact le_rfl

theorem energy_nn (B : Mark) : 0 ≤ energy B :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => local_energy_nn a b B

lemma energy_pos_witness (B : Mark) (a b : V) (h : 0 < (localMark a b B).2) :
    0 < energy B := by
  apply sum_pos' (fun i _ => sum_nonneg (fun j _ => local_energy_nn i j B))
  exact ⟨a,mem_univ a,sum_pos' (fun j _ => local_energy_nn a j B) ⟨b,mem_univ b,h⟩⟩

lemma passed_of_score_neg (B : Mark) (h : score B < 0) : passed B = true := by
  simp only [passed,total_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨h.le,energy_nn B⟩,Or.inl (Or.inl (Or.inl h))⟩,Or.inl (Or.inl h)⟩

lemma passed_of_score_le (B : Mark) (h : score B ≤ 0)
    (he : 0 < energy B ∨ pop B = 0 ∨ pop B = 32)
    (hr : pop B = 20 ∨ inHalf B = true) : passed B = true := by
  simp only [passed,total_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,fastPop_eq]
  refine ⟨⟨⟨h,energy_nn B⟩,?_⟩,?_⟩
  · simp only [or_assoc]
    exact Or.inr he
  · simp only [or_assoc]
    exact Or.inr hr

end Six
