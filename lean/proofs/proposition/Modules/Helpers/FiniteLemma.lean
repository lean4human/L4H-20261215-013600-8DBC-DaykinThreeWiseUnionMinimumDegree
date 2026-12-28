import Helpers.Cover
import Helpers.Reindex
/-! The universal six-dimensional inequality. -/


namespace Six

variable [Six.Evidence]

theorem finite_lemma (B : Mark) (h : cap B) :
    score B ≤ 0 ∧ 0 ≤ energy B ∧
      (score B < 0 ∨ 0 < energy B ∨ pop B = 0 ∨ pop B = 32) := by
  obtain ⟨i,P,hP⟩ := covered B h
  rw [score_change P hP,energy_change P hP,pop_change P B _ hP]
  have hh := rep_pass i
  simp only [passed,total_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,fastPop_eq] at hh
  exact ⟨hh.1.1.1,hh.1.1.2,by simpa [or_assoc] using hh.1.2⟩

def InHalf (B : Mark) : Prop := ∃ c, ∀ v, B v = true → bit c v = true

omit [Six.Evidence] in
lemma inHalf_spec {B : Mark} (hh : inHalf B = true) : InHalf B := by
  simp only [inHalf,List.any_eq_true,List.mem_finRange,List.all_eq_true,
    forall_const,true_and,Bool.or_eq_true,Bool.not_eq_true'] at hh
  obtain ⟨c,hc⟩ := hh
  exact ⟨c,fun v hv => (hc v).resolve_left (by simp [hv])⟩

lemma rigid (B : Mark) (h : cap B) (hz : score B = 0) : pop B = 20 ∨ InHalf B := by
  obtain ⟨i,P,hP⟩ := covered B h
  rw [score_change P hP] at hz
  have hh := rep_pass i
  simp only [passed,total_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,fastPop_eq] at hh
  rcases hh.2 with (hn | hp) | hc
  · rw [hz] at hn
    exact (lt_irrefl _ hn).elim
  · exact Or.inl ((pop_change P B _ hP).trans hp)
  · obtain ⟨c,hc⟩ := inHalf_spec hc
    right
    refine ⟨P.form c, fun v hv => ?_⟩
    rw [← P.dual]
    exact hc (P.point v) (by rw [← hP]; exact hv)

theorem strict_score {B : Mark} (h : cap B) (r : ℝ) (hr : 0 < r) :
    (score B : ℝ) - r * energy B ≤ 0 ∧
    ((score B : ℝ) - r * energy B = 0 → pop B = 0 ∨ pop B = 32) := by
  obtain ⟨hs,he,hh⟩ := finite_lemma B h
  have hs' : (score B : ℝ) ≤ 0 := by exact_mod_cast hs
  have he' : (0:ℝ) ≤ energy B := by exact_mod_cast he
  have ha := mul_nonneg hr.le he'
  refine ⟨by linarith, ?_⟩
  intro hz
  rcases hh with h1 | h2 | hp
  · have : (score B : ℝ) < 0 := by exact_mod_cast h1
    linarith
  · have : (0:ℝ) < energy B := by exact_mod_cast h2
    linarith [mul_pos hr this]
  · exact hp


end Six
