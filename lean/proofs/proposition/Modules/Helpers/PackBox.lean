import Helpers.PackOps
import Helpers.Slices6
open Finset
namespace Six

def walP (B : Mark) (a : V) : Nat := packI (fun c => wal B (c ⊹ a))

def boxR (w u v t : Nat) : Nat := (w + u + v + t) / 4
def boxX (w u v t : Nat) : Nat := (w + v + 256 * laneOnes - u - t) / 4
def boxY (w u v t : Nat) : Nat := boxX w v u t
def boxZ (w u v t : Nat) : Nat := boxX w u t v

lemma bound_sum64 (f : V → Int) (h : ∀ i, -1 ≤ f i ∧ f i ≤ 1) :
    -64 ≤ ∑ i, f i ∧ (∑ i, f i) ≤ 64 := by
  constructor
  · have hs := sum_le_sum (s := univ) (f := fun _ => (-1:Int)) (g := f)
      (fun i _ => (h i).1)
    simpa [V] using hs
  · have hs := sum_le_sum (s := univ) (f := f) (g := fun _ => (1:Int))
      (fun i _ => (h i).2)
    simpa [V] using hs

lemma part_bounds (S B : Mark) (c : V) : -64 ≤ part S B c ∧ part S B c ≤ 64 := by
  apply bound_sum64
  intro v
  simp only [ind, sgn]
  cases S v <;> cases B v <;> cases bit c v <;> decide

lemma wal_bounds (B : Mark) (c : V) : -64 ≤ wal B c ∧ wal B c ≤ 64 := by
  rw [wal_eq]
  apply bound_sum64
  intro v
  simp only [ind, sgn]
  cases B v <;> cases bit c v <;> decide

lemma snap_bounds (B : Mark) (a b c : V) :
    (-64 ≤ (snap a b B c).r ∧ (snap a b B c).r ≤ 64) ∧
    (-64 ≤ (snap a b B c).x ∧ (snap a b B c).x ≤ 64) ∧
    (-64 ≤ (snap a b B c).y ∧ (snap a b B c).y ≤ 64) ∧
    (-64 ≤ (snap a b B c).z ∧ (snap a b B c).z ≤ 64) :=
  ⟨part_bounds _ _ _,part_bounds _ _ _,part_bounds _ _ _,part_bounds _ _ _⟩

lemma four_snap (B : Mark) (a b c : V) :
    4 * (snap a b B c).r = wal B c + wal B (c ⊹ a) + wal B (c ⊹ b) + wal B (c ⊹ (a ⊹ b)) ∧
    4 * (snap a b B c).x = wal B c - wal B (c ⊹ a) + wal B (c ⊹ b) - wal B (c ⊹ (a ⊹ b)) ∧
    4 * (snap a b B c).y = wal B c + wal B (c ⊹ a) - wal B (c ⊹ b) - wal B (c ⊹ (a ⊹ b)) ∧
    4 * (snap a b B c).z = wal B c - wal B (c ⊹ a) - wal B (c ⊹ b) + wal B (c ⊹ (a ⊹ b)) := by
  have r := four_part B a b c false false
  have x := four_part B a b c true false
  have y := four_part B a b c false true
  have z := four_part B a b c true true
  simp at r x y z
  simp only [snap, sub_eq_add_neg]
  exact ⟨r,x,y,z⟩

lemma boxR_eq (B : Mark) (a b : V) :
    boxR (walP B 0) (walP B a) (walP B b) (walP B (a ⊹ b)) =
    packI (fun c => (snap a b B c).r) := by
  have eqn : walP B 0 + walP B a + walP B b + walP B (a ⊹ b) =
      4 * packI (fun c => (snap a b B c).r) := by
    simp only [walP, packI, pack_add, pack_mul, plus_zero]
    apply congrArg pack
    funext c
    have h := (four_snap B a b c).1
    have h0 := (wal_bounds B c).1
    have h1 := (wal_bounds B (c ⊹ a)).1
    have h2 := (wal_bounds B (c ⊹ b)).1
    have h3 := (wal_bounds B (c ⊹ (a ⊹ b))).1
    omega
  rw [boxR,eqn,Nat.mul_div_cancel_left _ (by decide)]

lemma boxX_rule (B : Mark) (a b d : V) (S : V → Int)
    (h : ∀ c, 4 * S c = wal B c - wal B (c ⊹ a) + wal B (c ⊹ b) - wal B (c ⊹ d)) :
    boxX (walP B 0) (walP B a) (walP B b) (walP B d) = packI S := by
  have eqn : walP B 0 + walP B b + 256 * laneOnes =
      4 * packI S + walP B d + walP B a := by
    simp only [lanes_eq,walP, packI, pack_add, pack_mul, plus_zero]
    apply congrArg pack
    funext c
    have h0 := wal_bounds B c
    have h1 := wal_bounds B (c ⊹ a)
    have h2 := wal_bounds B (c ⊹ b)
    have h3 := wal_bounds B (c ⊹ d)
    have hh := h c
    omega
  rw [boxX,eqn,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

lemma boxX_eq (B : Mark) (a b : V) :
    boxX (walP B 0) (walP B a) (walP B b) (walP B (a ⊹ b)) =
    packI (fun c => (snap a b B c).x) :=
  boxX_rule _ _ _ _ _ (fun c => (four_snap B a b c).2.1)

lemma boxY_eq (B : Mark) (a b : V) :
    boxY (walP B 0) (walP B a) (walP B b) (walP B (a ⊹ b)) =
    packI (fun c => (snap a b B c).y) := by
  apply boxX_rule
  intro c
  have h := (four_snap B a b c).2.2.1
  omega

lemma boxZ_eq (B : Mark) (a b : V) :
    boxZ (walP B 0) (walP B a) (walP B b) (walP B (a ⊹ b)) =
    packI (fun c => (snap a b B c).z) := by
  apply boxX_rule
  intro c
  have h := (four_snap B a b c).2.2.2
  omega

end Six
