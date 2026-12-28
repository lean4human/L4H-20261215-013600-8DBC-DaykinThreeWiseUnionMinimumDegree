import Helpers.CosetBase

/-!
One point per coset suffices for the signed statistics

The four translates of c have the same root component. The other
three components change by an even number of sign reversals, so the
signed products and all squares remain unchanged. We select the least
translate to count each four-element coset once.
-/
open Finset
namespace Six
namespace FourCosets

def least (a b c : V) : Prop :=
  c < (c ⊹ a) ∧ c < (c ⊹ b) ∧ c < (c ⊹ (a ⊹ b))

instance (a b c : V) : Decidable (least a b c) := by unfold least; infer_instance

private theorem shifted (a b c : V) : (a ⊹ b) ⊹ c = (a ⊹ c) ⊹ b := by
  rw [plus_assoc, plus_comm b c, ← plus_assoc]

private theorem cancel (a b : V) : (a ⊹ b) ⊹ a = b := by
  rw [plus_comm a b, plus_cancel]

private theorem apart (a b c : V) (h : a ≠ b) : c ⊹ a ≠ c ⊹ b := by
  intro he
  apply h
  rw [← cancel c a, he, cancel]

private theorem nonzero (a c : V) (h : a ≠ 0) : c ≠ c ⊹ a := by
  exact fun he => apart 0 a c h.symm ((plus_zero c).trans he)

private theorem one_of_four {M : Type} [AddMonoid M] (v : M) (x y z w : V)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : x ≠ w) (h₄ : y ≠ z) (h₅ : y ≠ w) (h₆ : z ≠ w) :
    (if x < y ∧ x < z ∧ x < w then v else 0) +
    (if y < x ∧ y < w ∧ y < z then v else 0) +
    (if z < w ∧ z < x ∧ z < y then v else 0) +
    (if w < z ∧ w < y ∧ w < x then v else 0) = v := by
  split_ifs <;> (try simp only [add_zero, zero_add]) <;> grind

private theorem unique {M : Type} [AddMonoid M] (a b c : V) (h : Valid a b) (v : M) :
    (if least a b c then v else 0) + (if least a b (c ⊹ a) then v else 0) +
    (if least a b (c ⊹ b) then v else 0) + (if least a b (c ⊹ (a ⊹ b)) then v else 0) =
      v := by
  have hn : a ⊹ b ≠ 0 := by
    intro he
    have hh := plus_cancel a b
    rw [he, zero_plus] at hh
    exact h.2.2 hh.symm
  have ha : a ≠ a ⊹ b := nonzero b a h.2.1
  have hb : b ≠ a ⊹ b := by rw [plus_comm]; exact nonzero a b h.1
  have h₁ : c ⊹ a ⊹ (a ⊹ b) = c ⊹ b := by rw [← plus_assoc, plus_cancel]
  have h₂ : c ⊹ b ⊹ (a ⊹ b) = c ⊹ a := by rw [plus_comm a b, ← plus_assoc, plus_cancel]
  have h₃ : c ⊹ (a ⊹ b) ⊹ a = c ⊹ b := by rw [plus_assoc, cancel]
  have h₄ : c ⊹ (a ⊹ b) ⊹ b = c ⊹ a := by rw [plus_assoc, plus_cancel]
  have h₅ : c ⊹ b ⊹ a = c ⊹ (a ⊹ b) := by rw [shifted, plus_assoc]
  simp only [least, plus_cancel, h₁, h₂, h₃, h₄, h₅, plus_assoc c a b]
  exact one_of_four v _ _ _ _ (nonzero a c h.1) (nonzero b c h.2.1) (nonzero _ c hn)
    (apart _ _ _ h.2.2) (apart _ _ _ ha) (apart _ _ _ hb)

theorem orbit_sum {M : Type} [AddCommMonoid M] (a b : V) (h : Valid a b) (f : V → M)
    (ha : ∀ c, f (c ⊹ a) = f c) (hb : ∀ c, f (c ⊹ b) = f c) :
    (4:Nat) • (∑ c ∈ univ.filter (least a b), f c) = ∑ c, f c := by
  let g : V → M := fun c => if least a b c then f c else 0
  have hh (v : V) : (∑ c, g c) = ∑ c, g (c ⊹ v) :=
    (Equiv.sum_comp (translate v) g).symm
  have all (s : M) : (4:Nat) • s = s + s + s + s := by
    simp only [show (4:Nat) = Nat.succ (Nat.succ (Nat.succ 1)) by rfl, succ_nsmul, zero_nsmul, zero_add]
  rw [sum_filter, all]
  change (∑ c, g c) + (∑ c, g c) + (∑ c, g c) + (∑ c, g c) = _
  have ea := hh a
  have eb := hh b
  have eab := hh (a ⊹ b)
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ea) eb) eab) ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have hab : f (c ⊹ (a ⊹ b)) = f c := by rw [← plus_assoc, hb, ha]
  simp only [g, hab, ha, hb]
  exact unique a b c h (f c)

theorem card (a b : V) (h : Valid a b) : (univ.filter (least a b)).card = 16 := by
  have hh := orbit_sum a b h (fun _ => (1:Nat)) (fun _ => rfl) (fun _ => rfl)
  simp [V] at hh
  omega

private theorem pivots : ∀ a, pivotMask a = pack (fun c => if c < (c ⊹ a) then 1 else 0) :=
  by decide +kernel

theorem mask_ands (s t : Finset V) : pword s &&& pword t = pword (s ∩ t) := by
  have hp (u : Finset V) : pword u = pack (fun c => if c ∈ u then 1 else 0) := by
    simp [pword, pack, ite_mul]
  rw [hp, hp, hp, pack_and]
  · apply congrArg pack
    funext c
    by_cases hs : c ∈ s <;> by_cases ht : c ∈ t <;> simp [hs, ht]
  all_goals intro c; split <;> decide

theorem mask (a b : V) : cosetMask a b = pword (univ.filter (least a b)) := by
  have hp (v : V) : pivotMask v = pword (univ.filter (fun c => c < (c ⊹ v))) := by
    rw [pivots]
    simp [pword, pack, sum_filter, ite_mul]
  rw [cosetMask, hp, hp, hp, mask_ands, mask_ands]
  apply congrArg pword
  ext c
  simp [least]

theorem mask_picked (a b : V) (h : Valid a b) (R : V → Int)
    (hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64) :
    pickMask a b (packI R) &&& cosetMask a b = pword ((picked a b R).filter (least a b)) := by
  rw [pickMask_eq a b h R hr, mask, mask_ands]
  apply congrArg pword
  ext c
  simp

theorem mask_card (a b : V) (h : Valid a b) (s : Finset V) :
    (s.filter (least a b)).card ≤ 16 := by
  rw [← card a b h]
  exact card_le_card (filter_subset_filter _ (subset_univ s))

private theorem eq_translate (c a v : V) : (c ⊹ a = v) ↔ c = v ⊹ a := by
  constructor
  · intro h
    rw [← h, plus_cancel]
  · intro h
    rw [h, plus_cancel]

private theorem outside_left (a b c : V) : outside a b (c ⊹ a) = outside a b c := by
  apply Bool.eq_iff_iff.mpr
  simp [outside, eq_translate, cancel, plus_comm b a, and_assoc, and_left_comm, and_comm]

private theorem outside_right (a b c : V) : outside a b (c ⊹ b) = outside a b c := by
  apply Bool.eq_iff_iff.mpr
  simp [outside, eq_translate, plus_cancel, and_assoc, and_left_comm, and_comm]

private theorem shift (S B : Mark) (a c : V) (q : Int)
    (h : ∀ v, S v = true → sgn a v = q) :
    part S B (c ⊹ a) = part S B c * q := by
  rw [part, part, sum_mul]
  apply sum_congr rfl
  intro v _
  cases hv : S v
  · simp
  · simp [sgn_add_left, h v hv, mul_assoc]

theorem shift_a (B : Mark) (a b c : V) :
    snap a b B (c ⊹ a) =
      ⟨(snap a b B c).r, -(snap a b B c).x, (snap a b B c).y, -(snap a b B c).z⟩ := by
  unfold snap
  rw [shift (root a b) B a c 1, shift (first a b) B a c (-1),
      shift (second a b) B a c 1, shift (third a b) B a c (-1)]
  · simp
  all_goals
    intro v
    cases ha : bit a v <;> simp [root, first, second, third, sgn, ha]

theorem shift_b (B : Mark) (a b c : V) :
    snap a b B (c ⊹ b) =
      ⟨(snap a b B c).r, (snap a b B c).x, -(snap a b B c).y, -(snap a b B c).z⟩ := by
  unfold snap
  rw [shift (root a b) B b c 1, shift (first a b) B b c 1,
      shift (second a b) B b c (-1), shift (third a b) B b c (-1)]
  · simp
  all_goals
    intro v
    cases hb : bit b v <;> simp [root, first, second, third, sgn, hb]

def contribution (B : Mark) (a b c : V) : Stats :=
  let t := snap a b B c
  if outside a b c && t.r == -(snap a b B 0).r then item t.x t.y t.z else 0

theorem shift_stats_a (B : Mark) (a b c : V) :
    contribution B a b (c ⊹ a) = contribution B a b c := by
  simp [contribution, outside_left, shift_a, item]

theorem shift_stats_b (B : Mark) (a b c : V) :
    contribution B a b (c ⊹ b) = contribution B a b c := by
  simp [contribution, outside_right, shift_b, item]

theorem sum_eq (B : Mark) (a b : V) (h : Valid a b) :
    let T := snap a b B
    let P := picked a b (fun c => (T c).r)
    (4:Nat) • (∑ c ∈ P.filter (least a b), item (T c).x (T c).y (T c).z) =
      ∑ c ∈ P, item (T c).x (T c).y (T c).z := by
  intro T P
  have he : P.filter (least a b) = (univ.filter (least a b)).filter
      (fun c => outside a b c && (T c).r == -(T 0).r) := by
    ext c
    simp [P, picked, and_comm]
  rw [he, sum_filter]
  change _ = ∑ c ∈ univ.filter (fun c => outside a b c && (T c).r == -(T 0).r),
      item (T c).x (T c).y (T c).z
  conv_rhs => rw [sum_filter]
  exact orbit_sum a b h (contribution B a b) (shift_stats_a B a b) (shift_stats_b B a b)

theorem fourfold {w : Nat} {s : Stats} (h : PackedStats.Invariant 16 w s) :
    PackedStats.Invariant 64 (4*w) ((4:Nat) • s) := by
  have he : (4:Nat) • s = s+s+s+s := by
    simp only [show (4:Nat) = Nat.succ (Nat.succ (Nat.succ 1)) by rfl, succ_nsmul,
      zero_nsmul, zero_add]
  rw [he]
  rcases h with ⟨hc, h₀, h₁, h₂, h₃⟩
  constructor <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

end FourCosets

theorem cosetStats_eq (B : Mark) (a b : V) (h : Valid a b) :
    let T := snap a b B
    FastStatsSpec (cosetStats a b (packI fun c => (T c).r) (packI fun c => (T c).x)
      (packI fun c => (T c).y) (packI fun c => (T c).z))
      (signedStats a b (packI fun c => (T c).r) (packI fun c => (T c).x)
        (packI fun c => (T c).y) (packI fun c => (T c).z)) := by
  intro T
  let R := fun c => (T c).r
  let X := fun c => (T c).x
  let Y := fun c => (T c).y
  let Z := fun c => (T c).z
  let S := (picked a b R).filter (FourCosets.least a b)
  have hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64 := fun i => (snap_bounds B a b i).1
  have hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64 := fun i => (snap_bounds B a b i).2.1
  have hy : ∀ i, -64 ≤ Y i ∧ Y i ≤ 64 := fun i => (snap_bounds B a b i).2.2.1
  have hz : ∀ i, -64 ≤ Z i ∧ Z i ≤ 64 := fun i => (snap_bounds B a b i).2.2.2
  have hg := PackedStats.gather_ok X Y Z hx hy hz 16 S
  rw [gather_eq X Y Z hx hy hz 16 S (FourCosets.mask_card a b h _)] at hg
  have hh := FourCosets.fourfold hg
  have he : (4:Nat) • (∑ c ∈ S, item (X c) (Y c) (Z c)) =
      ∑ c ∈ picked a b R, item (X c) (Y c) (Z c) := FourCosets.sum_eq B a b h
  rw [he] at hh
  rw [cosetStats, FourCosets.mask_picked a b h R hr, signedStats_eq a b h R X Y Z hr hx hy hz]
  exact PackedStats.decode hh



end Six
