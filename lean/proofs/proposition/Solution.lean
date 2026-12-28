import Target
import Helpers.Sharp
import Helpers.Certificate

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn F _hc hu
  letI : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega)
  letI : Six.Evidence := Six.evidenceChecked
  obtain ⟨i, hi⟩ := Daykin.daykin F (by simpa using hn) hu
  exact ⟨i, by simpa only [daykinDegree, Fintype.card_fin] using hi⟩
