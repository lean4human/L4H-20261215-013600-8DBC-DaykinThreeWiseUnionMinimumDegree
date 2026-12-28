import Helpers.SmallCube
import Helpers.Cayley
/-! All homomorphisms from the six-dimensional space to the large cube.
We retain singular maps, so the two translates used for averaging are independent. -/
noncomputable section

open Daykin Finset
namespace Six
variable {ι : Type}

def AdditiveMap (u : V → Cube ι) : Prop := ∀ x y, u (x ⊹ y) = u x ⊞ u y

abbrev Lin (ι : Type) := {u : V → Cube ι // AdditiveMap u}

def origin : Lin ι := ⟨fun _ => white,fun _ _ => by simp⟩

lemma map_add (u : Lin ι) (x y : V) : u.val (x ⊹ y) = u.val x ⊞ u.val y := u.property _ _

@[simp] lemma map_white (u : Lin ι) : u.val 0 = white := by
  simpa using map_add u 0 0

def translateGate (t : Bool) (x : Cube ι) : Cube ι := if t then x else white
lemma gate_add (p q : Bool) (x : Cube ι) :
    translateGate (xor p q) x = translateGate p x ⊞ translateGate q x := by
  cases p <;> cases q <;> simp [translateGate]

def liftBy (a : V) (x : Cube ι) (u : Lin ι) : Lin ι :=
  ⟨fun v => u.val v ⊞ translateGate (bit a v) x, by
    intro v w
    simp only [map_add,bit_add,gate_add,join_assoc,join_comm,join_left]⟩

lemma lift_inv (a : V) (x : Cube ι) (u : Lin ι) : liftBy a x (liftBy a x u) = u := by
  apply Subtype.ext
  funext v
  simp [liftBy]

def mover (a : V) (x : Cube ι) : Lin ι ≃ Lin ι where
  toFun := liftBy a x
  invFun := liftBy a x
  left_inv := lift_inv a x
  right_inv := lift_inv a x

def tilt (a b : V) (x y : Cube ι) := (mover a x).trans (mover b y)

lemma tilt_val (a b : V) (x y : Cube ι) (u : Lin ι) (v : V) :
    ((tilt a b x y) u).val v = u.val v ⊞ translateGate (bit a v) x ⊞ translateGate (bit b v) y := rfl

open Classical in
def mark (f : Cube ι → ℝ) (u : Lin ι) : Mark := fun v => decide (f (u.val v) ≠ 0)

@[simp] lemma mark_true (f : Cube ι → ℝ) (u : Lin ι) (v : V) :
    mark f u v = true ↔ f (u.val v) ≠ 0 := by simp [mark]

lemma mark_cap {f : Cube ι → ℝ} (h : Free f) (u : Lin ι) : cap (mark f u) := by
  intro x y hx hy
  simp only [mark_true] at hx hy
  simp [mark,map_add,h _ _ hx hy]

variable [DecidableEq ι] [Fintype ι]
instance lin_decidable (u : V → Cube ι) : Decidable (AdditiveMap u) := by
  unfold AdditiveMap
  infer_instance

omit [DecidableEq ι] [Fintype ι] in
theorem mark_line (f : Cube ι → ℝ) (h : Free f) (x y : Cube ι) :
    pop (mark f (tilt 1 2 x y origin)) =
      (if f x ≠ 0 then 16 else 0) + (if f y ≠ 0 then 16 else 0) +
      (if f (x ⊞ y) ≠ 0 then 16 else 0) := by
  classical
  let i : Bool := decide (f x ≠ 0)
  let j : Bool := decide (f y ≠ 0)
  let k : Bool := decide (f (x ⊞ y) ≠ 0)
  have he : mark f (tilt 1 2 x y origin) =
      (fun v => if bit 1 v then (if bit 2 v then k else i) else
                  (if bit 2 v then j else false)) := by
    funext v
    cases h1 : bit 1 v <;> cases h2 : bit 2 v <;>
      simp [mark,tilt_val,h1,h2,origin,translateGate,i,j,k,h.white_zero]
  rw [he,pair_pop]
  simp [i,j,k]

end Six
