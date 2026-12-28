import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
  Elementary Walsh analysis on a finite cube.
  We use the characters evaluated at the COMPLEMENT of each point.
  This convention eliminates parity signs from the covering obstruction.
-/

open Finset
noncomputable section
namespace Daykin
variable {ι : Type} [DecidableEq ι]

abbrev Cube (ι : Type) := ι → Bool

def blank : Cube ι := fun _ => false

def put (x : Cube ι) (i : ι) (v : Bool) : Cube ι :=
  fun j => if j = i then v else x j

@[simp] lemma put_here (x : Cube ι) (i : ι) (v : Bool) : put x i v i = v := by
  simp [put]

@[simp] lemma put_other (x : Cube ι) {i j : ι} (v : Bool) (h : j ≠ i) :
    put x i v j = x j := by simp [put, h]

def tog (i : ι) (x : Cube ι) : Cube ι := put x i (!(x i))

@[simp] lemma tog_twice (i : ι) (x : Cube ι) : tog i (tog i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [tog]
  · simp [tog, h]

def sg (s x : Bool) : ℝ := if s && !x then -1 else 1

variable [Fintype ι]

def size (ι : Type) [DecidableEq ι] [Fintype ι] : ℝ := Fintype.card (Cube ι)
lemma size_pos (ι : Type) [DecidableEq ι] [Fintype ι] : 0 < size ι := by
  unfold size
  positivity

lemma sum_tog (i : ι) (f : Cube ι → ℝ) : ∑ x, f (tog i x) = ∑ x, f x :=
  Fintype.sum_equiv (⟨tog i, tog i, tog_twice i, tog_twice i⟩ : Cube ι ≃ Cube ι)
    _ f (fun _ => rfl)

lemma cancel (i : ι) (f : Cube ι → ℝ) (h : ∀ s, f (tog i s) = -f s) :
    ∑ s, f s = 0 := by
  have ht := sum_tog i f
  simp only [h, sum_neg_distrib] at ht
  linarith

def chi (s x : Cube ι) : ℝ := ∏ i, sg (s i) (x i)

omit [DecidableEq ι] in
@[simp] lemma chi_blank (x : Cube ι) : chi blank x = 1 := by
  simp [chi, blank, sg]

omit [DecidableEq ι] in
lemma chi_sq (s x : Cube ι) : chi s x * chi s x = 1 := by
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold sg
  split <;> simp

omit [DecidableEq ι] in
lemma chi_abs (s x : Cube ι) : |chi s x| = 1 := by
  have h : |chi s x| ^ 2 = 1 := by rw [sq_abs, sq, chi_sq]
  nlinarith [abs_nonneg (chi s x)]

lemma chi_tog (i : ι) (s x : Cube ι) :
    chi (tog i s) x = chi s x * (if x i then 1 else -1) := by
  unfold chi
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => sg (s j) (x j)) (mem_univ i), mul_assoc]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [tog, (mem_erase.mp hj).1]
  · simp only [tog, put_here]
    cases s i <;> cases x i <;> simp [sg]

lemma chi_tog_right (i : ι) (s x : Cube ι) (hs : s i = true) :
    chi s (tog i x) = -chi s x := by
  unfold chi
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => sg (s j) (x j)) (mem_univ i), ← mul_neg]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [tog, (mem_erase.mp hj).1]
  · simp only [tog, put_here, hs]
    cases x i <;> simp [sg]

theorem orth (x y : Cube ι) :
    ∑ s, chi s x * chi s y = if x = y then size ι else 0 := by
  split
  next h => subst y; simp [chi_sq, size]
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply cancel i
    intro s
    rw [chi_tog, chi_tog]
    cases a : x i <;> cases b : y i <;> simp_all

theorem orth_three (x y z : Cube ι) (i : ι)
    (hx : x i = false) (hy : y i = false) (hz : z i = false) :
    ∑ s, chi s x * chi s y * chi s z = 0 := by
  apply cancel i
  intro s
  simp [chi_tog, hx, hy, hz]

end Daykin
