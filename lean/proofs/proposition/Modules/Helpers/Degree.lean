import Helpers.Sections

/-!
  A minimum-degree upper bound for any finite family with no three members
  covering the whole ground set. Repetitions among the three are allowed.
  No closure, regularity, or covering hypothesis is imposed on the input.
-/

open Finset
noncomputable section
namespace Daykin

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def support (x : Cube ι) : Finset ι := univ.filter fun j => x j = true

omit [DecidableEq ι] in
@[simp] lemma mem_support {x : Cube ι} {i : ι} :
    i ∈ support x ↔ x i = true := by simp [support]

def asSet : Cube ι ≃ Finset ι where
  toFun := support
  invFun := fun A i => decide (i ∈ A)
  left_inv := by
    intro x
    funext i
    simp
  right_inv := by
    intro A
    ext i
    simp

lemma size_eq (ι : Type) [DecidableEq ι] [Fintype ι] :
    size ι = (2:ℝ) ^ (Fintype.card ι) := by
  rw [size, Fintype.card_congr (asSet (ι := ι)), Fintype.card_finset]
  push_cast
  rfl

def hull (F : Finset (Finset ι)) (x : Cube ι) : ℝ :=
  if ∃ A ∈ F, support x ⊆ A then 1 else 0

lemma hull_binary (F : Finset (Finset ι)) : Binary (hull F) := by
  intro x
  unfold hull
  split <;> simp

lemma hull_down (F : Finset (Finset ι)) : Down (hull F) := by
  intro x y h
  unfold hull
  split
  next hy =>
    obtain ⟨A, ha, hyA⟩ := hy
    have hx : support x ⊆ A := fun i hi =>
      hyA (mem_support.mpr (h i (mem_support.mp hi)))
    rw [if_pos (show ∃ B ∈ F, support x ⊆ B from ⟨A, ha, hx⟩)]
  next => split <;> norm_num

lemma hull_nonzero {F : Finset (Finset ι)} {x : Cube ι} (h : hull F x ≠ 0) :
    ∃ A ∈ F, support x ⊆ A := by
  by_contra he
  exact h (if_neg he)

lemma hull_cross {F : Finset (Finset ι)}
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ univ) :
    Cross (hull F) (hull F) (hull F) := by
  intro x y z hx hy hz
  obtain ⟨A, ha, xa⟩ := hull_nonzero hx
  obtain ⟨B, hb, yb⟩ := hull_nonzero hy
  obtain ⟨C, hc, zc⟩ := hull_nonzero hz
  by_contra! hn
  apply h A ha B hb C hc
  apply eq_univ_of_forall
  intro i
  by_cases ex : x i = true
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (xa (mem_support.mpr ex)))))
  by_cases ey : y i = true
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (yb (mem_support.mpr ey)))))
  have ez : z i = true := by simpa using hn i (by simpa using ex) (by simpa using ey)
  exact mem_union.mpr (.inr (zc (mem_support.mpr ez)))

def occupied (f : Cube ι → ℝ) (i : ι) (x : Cube ι) : ℝ :=
  if x i then f x else 0

lemma link_sum (f : Cube ι → ℝ) (i : ι) :
    ∑ x, slice f i true x = 2 * ∑ x, occupied f i x := by
  have he : ∀ x, slice f i true x = occupied f i x + occupied f i (tog i x) := by
    intro x
    have ex : put x i (x i) = x := by
      funext j
      by_cases h : j = i <;> simp [put, h]
    unfold occupied slice tog
    cases h : x i <;> simp [h] at ex ⊢
    exact congrArg f ex
  simp_rw [he]
  rw [sum_add_distrib, sum_tog]
  ring

lemma degree_le {F : Finset (Finset ι)} (i : ι) :
    ((F.filter fun A => i ∈ A).card : ℝ) ≤ ∑ x, occupied (hull F) i x := by
  let D := F.filter fun A => i ∈ A
  have he : (D.card : ℝ) = ∑ x : Cube ι, if support x ∈ D then (1:ℝ) else 0 := by
    have ht := Fintype.sum_equiv (asSet (ι := ι))
      (fun x => if support x ∈ D then (1:ℝ) else 0)
      (fun A => if A ∈ D then (1:ℝ) else 0) (fun _ => rfl)
    rw [ht, sum_boole]
    simp
  rw [show F.filter (fun A => i ∈ A) = D from rfl, he]
  apply sum_le_sum
  intro x _
  split
  next h =>
    obtain ⟨ha, hi⟩ := mem_filter.mp h
    have hx : ∃ A ∈ F, support x ⊆ A := ⟨support x, ha, Subset.rfl⟩
    simp [occupied, mem_support.mp hi, hull, hx]
  next =>
    unfold occupied
    split
    · rcases hull_binary F x with h | h <;> simp [h]
    · exact le_rfl

end Daykin
