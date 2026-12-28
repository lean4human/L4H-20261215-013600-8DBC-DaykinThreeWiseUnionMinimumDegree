import Helpers.ZeroCases
import Helpers.EnergyNN
namespace Six

theorem passed_0 (h : score (reprB 0) ≤ 0) : passed (reprB 0) = true :=
  passed_of_score_le _ h (Or.inr (Or.inl pop_0)) (Or.inr inHalf_0)

theorem energy_pos_10 : 0 < energy (reprB 10) := by
  apply energy_pos_witness _ 1 16
  rw [← local_eq]
  decide +kernel

theorem passed_10 (h : score (reprB 10) ≤ 0) : passed (reprB 10) = true :=
  passed_of_score_le _ h (Or.inl energy_pos_10) (Or.inr inHalf_10)

theorem energy_pos_38 : 0 < energy (reprB 38) := by
  apply energy_pos_witness _ 1 2
  rw [← local_eq]
  decide +kernel

theorem passed_38 (h : score (reprB 38) ≤ 0) : passed (reprB 38) = true :=
  passed_of_score_le _ h (Or.inl energy_pos_38) (Or.inr inHalf_38)

theorem energy_pos_527 : 0 < energy (reprB 527) := by
  apply energy_pos_witness _ 1 3
  rw [← local_eq]
  decide +kernel

theorem passed_527 (h : score (reprB 527) ≤ 0) : passed (reprB 527) = true :=
  passed_of_score_le _ h (Or.inl energy_pos_527) (Or.inl pop_527)

theorem energy_pos_533 : 0 < energy (reprB 533) := by
  apply energy_pos_witness _ 1 2
  rw [← local_eq]
  decide +kernel

theorem passed_533 (h : score (reprB 533) ≤ 0) : passed (reprB 533) = true :=
  passed_of_score_le _ h (Or.inl energy_pos_533) (Or.inr inHalf_533)

theorem passed_538 (h : score (reprB 538) ≤ 0) : passed (reprB 538) = true :=
  passed_of_score_le _ h (Or.inr (Or.inr pop_538)) (Or.inr inHalf_538)

end Six
