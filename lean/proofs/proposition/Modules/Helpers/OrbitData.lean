import Helpers.Action
/-! Data for a closed list of six-dimensional configurations. -/
namespace Six


@[simp] theorem table_apply {α : Type} (f : V → α) (i : V) : table f i = f i := by
  rfl

@[simp] lemma withTable_eq {α β : Type} (f : V → α) (g : (V → α) → β) :
    withTable f g = g f := by
  unfold withTable
  apply congrArg g
  funext i
  simp

def Check (M D : V → V) (B C : Mark) : Prop :=
  (∀ v, M v = 0 → v = 0) ∧ (∀ v, B v = C (M v)) ∧
    (∀ x y, M (x ⊹ y) = M x ⊹ M y ∧ bit x (M y) = bit (D x) y)
instance (M D : V → V) (B C : Mark) : Decidable (Check M D B C) := by
  unfold Check; infer_instance

theorem from_check {M D : V → V} {B C : Mark} (h : Check M D B C) :
    ∃ P : Change, ∀ x, B x = C (P.point x) := by
  obtain ⟨hm,hc,hp⟩ := h
  have hin : Function.Injective M := by
    intro x y he
    have hx : M (x ⊹ y) = 0 := by rw [(hp x y).1, he, plus_self]
    have hy := hm _ hx
    rw [← plus_cancel x y, hy, zero_plus]
  have hb : Function.Bijective M := ⟨hin, Finite.surjective_of_injective hin⟩
  have hi : Function.Injective D := by
    intro x y he
    apply bit_separate
    intro u
    obtain ⟨v,rfl⟩ := hb.2 u
    rw [(hp x v).2, (hp y v).2, he]
  have hd : Function.Bijective D := ⟨hi, Finite.surjective_of_injective hi⟩
  exact ⟨⟨Equiv.ofBijective M hb, Equiv.ofBijective D hd, fun x y => (hp x y).1,
    fun x y => (hp x y).2⟩,hc⟩

end Six
