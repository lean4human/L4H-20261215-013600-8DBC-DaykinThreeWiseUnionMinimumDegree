import Helpers.GlobalBound

/-! Daykin's three-wise minimum-degree conjecture on an arbitrary finite
nonempty ground set. The first statement also covers n < 4. -/

open Finset
noncomputable section
namespace Daykin
variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]

variable [Six.Evidence]

theorem daykin_sharp (F : Finset (Finset ι))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ univ) :
    ∃ i : ι, 16 * (F.filter (fun A => i ∈ A)).card ≤ 2 ^ Fintype.card ι := by
  obtain ⟨s,hs⟩ := Six.spectral_bound (hull_binary F) (cross_free (hull_cross h))
  by_contra! hn
  have ht : ∀ i, (1:ℝ)/8 < dens (slice (hull F) i true) := by
    intro i
    rw [dens,link_sum,lt_div_iff₀ (size_pos ι),size_eq]
    have he : (2:ℝ)^Fintype.card ι < 16 * (F.filter (fun A => i ∈ A)).card := by
      exact_mod_cast hn i
    linarith [degree_le (F := F) i]
  exact not_lt.mpr hs (high_degree_spectral (hull_down F) ht s)

theorem daykin (F : Finset (Finset ι)) (hn : 4 ≤ Fintype.card ι)
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ univ) :
    ∃ i : ι, (F.filter (fun A => i ∈ A)).card ≤ 2 ^ (Fintype.card ι - 4) := by
  obtain ⟨i,hi⟩ := daykin_sharp F h
  rw [show (2:ℕ) ^ Fintype.card ι = 16 * 2 ^ (Fintype.card ι - 4) by
    rw [show 16 = (2:ℕ)^4 from rfl, ← pow_add, Nat.add_sub_of_le hn]] at hi
  exact ⟨i,le_of_mul_le_mul_left hi (by decide)⟩



end Daykin
