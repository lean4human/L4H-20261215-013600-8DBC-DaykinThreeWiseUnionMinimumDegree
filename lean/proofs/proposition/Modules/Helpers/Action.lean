import Helpers.SmallCube

/-! The only changes of variables needed on the six-dimensional space. -/

open Finset
namespace Six
structure Change where
  point : V ≃ V
  form : V ≃ V
  add : ∀ x y, point (x ⊹ y) = point x ⊹ point y
  dual : ∀ a x, bit a (point x) = bit (form a) x

def ident : Change where
  point := Equiv.refl _
  form := Equiv.refl _
  add _ _ := rfl
  dual _ _ := rfl

def thenChange (P Q : Change) : Change where
  point := P.point.trans Q.point
  form := Q.form.trans P.form
  add x y := by simp [P.add, Q.add]
  dual a x := by simp [Q.dual, P.dual]

@[simp] lemma Change.zero (P : Change) : P.point 0 = 0 := by
  simpa using P.add 0 0

lemma bit_add_left (a b c : V) : bit (a ⊹ b) c = xor (bit a c) (bit b c) := by
  rw [bit_comm, bit_add, bit_comm c a, bit_comm c b]

lemma Change.add_form (P : Change) (a b : V) :
    P.form (a ⊹ b) = P.form a ⊹ P.form b := by
  apply bit_separate
  intro x
  rw [← P.dual, bit_add_left, bit_add_left, P.dual, P.dual]

@[simp] lemma Change.zero_form (P : Change) : P.form 0 = 0 := by
  simpa using P.add_form 0 0

lemma Change.sign (P : Change) (a x : V) :
    sgn a (P.point x) = sgn (P.form a) x := by simp [sgn, P.dual]

lemma Change.valid (P : Change) (a b : V) : Valid (P.form a) (P.form b) ↔ Valid a b := by
  have he : ∀ x, P.form x = 0 ↔ x = 0 := fun x => by
    simpa using (P.form.injective.eq_iff (a := x) (b := 0))
  simp [Valid, he]

lemma Change.out (P : Change) (a b c : V) :
    outside (P.form a) (P.form b) (P.form c) = outside a b c := by
  have he : ∀ x, P.form x = 0 ↔ x = 0 := fun x => by
    simpa using (P.form.injective.eq_iff (a := x) (b := 0))
  apply Bool.eq_iff_iff.mpr
  simp [outside, ← P.add_form, he]

def Allowed (B : Mark) (z : V) : Prop :=
  B z = false ∧ z ≠ 0 ∧ ∀ t, B t = true → B (z ⊹ t) = false
instance (B : Mark) (z : V) : Decidable (Allowed B z) := by unfold Allowed; infer_instance

lemma can_add {B C D : Mark} (P : Change) {x : V}
    (hd : cap D) (hx : D x = true) (h : ∀ v, B v = C (P.point v))
    (hr : ∀ v, B v = if v = x then false else D v) :
    Allowed C (P.point x) := by
  refine ⟨by rw [← h, hr, if_pos rfl], ?_, ?_⟩
  · intro he
    have hz : x = 0 := P.point.injective (by rw [he, P.zero])
    have hc := hd x x hx hx
    simp [plus_self, ← hz, hx] at hc
  · intro t
    obtain ⟨v,rfl⟩ := P.point.surjective t
    rw [← P.add, ← h, ← h, hr, hr]
    intro hv
    split
    · rfl
    · exact hd x v hx (by split at hv <;> simp_all)

lemma pop_change (P : Change) (B C : Mark) (h : ∀ t, B t = C (P.point t)) :
    pop B = pop C := by
  unfold pop
  exact Fintype.sum_equiv P.point _ _ (fun v => by rw [h])

end Six
