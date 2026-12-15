import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

def daykinDegree {n : ℕ} (F : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (F.filter fun A => x ∈ A).card

def daykinCovering {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ x : Fin n, ∃ A ∈ F, x ∈ A

def daykinThreeWiseUnion {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ Finset.univ

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ F : Finset (Finset (Fin n)),
    daykinCovering F → daykinThreeWiseUnion F →
    ∃ x : Fin n, daykinDegree F x ≤ 2 ^ (n - 4)
