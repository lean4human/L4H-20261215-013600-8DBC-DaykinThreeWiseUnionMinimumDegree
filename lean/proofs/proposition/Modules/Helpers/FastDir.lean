import Helpers.PackedGram
import Mathlib.Tactic.Ring

/-! Directional scores with natural-number intermediates. All matrix
    elements use a common bias. An absent block encodes the value zero. -/
namespace Six

def gramBias : Nat := 3138550867693340381917894711603833208051177722232017256448

def gramRaw (t : Nat → Nat) (x y : Nat) : Nat :=
  let g := gramGroup x
  if g = gramGroup y then
    let v := t g
    if v = 0 then gramBias else
      (v >>> (192 * (gramWidth g * gramSlot x + gramSlot y))) %
        6277101735386680763835789423207666416102355444464034512896
  else gramBias

theorem gramRaw_eq (t : Nat → Nat) (x y : Nat) :
    (gramRaw t x y : Int) - gramBias = gramFast t x y := by
  by_cases h : gramGroup x = gramGroup y
  · by_cases h0 : t (gramGroup x) = 0
    · simp only [gramRaw, gramFast, gramRead, h, ite_true, h ▸ h0, sub_self]
    · simp only [gramRaw, gramFast, gramRead, ite_eq_left h, ite_eq_right h0]
      rfl
  · simp only [gramRaw, gramFast, ite_eq_right h, sub_self]

def dirDiag (k b : Nat) : Nat :=
  4 * gramRaw plTable k k + b * gramRaw snTable k k

def dirPos (k l sy sz a b : Nat) : Nat :=
  128 * gramRaw sqTable k l +
  8 * sz * gramRaw plTable k l +
  2 * a * gramRaw snTable k l +
  2 * sy * dirDiag k b +
  gramBias * (33555344 + 132 * b)

def dirNeg (k l sy sz a b : Nat) : Nat :=
  512 * gramRaw plTable k l +
  33554432 * gramRaw snTable k l +
  132 * dirDiag k b +
  gramBias * (8 * sz + 2 * a + 2 * sy * (4 + b))

theorem dir_eq (k l sy sz a b : Nat) :
    (dirPos k l sy sz a b : Int) - dirNeg k l sy sz a b =
      128 * sqFast k l + 8 * ((sz : Int) - 64) * plFast k l +
      2 * ((a : Int) - 16777216) * snFast k l +
      (2 * ((sy : Int) - 64) - 4) * (4 * plFast k k + (b : Int) * snFast k k) := by
  simp only [dirPos, dirNeg, dirDiag, sqFast, plFast, snFast,
    ← gramRaw_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem dirDiag_eq (k b : Nat) :
    (dirDiag k b : Int) - (gramBias : Int) * (4 + b) =
    4 * plFast k k + (b : Int) * snFast k k := by
  simp only [dirDiag, plFast, snFast, ← gramRaw_eq, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem gram_representative (x : Nat) :
    ∃ i : Key, gramAddress x = gramAddress i.val := by
  by_cases hx : x < 196
  · exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
  refine ⟨1, ?_⟩
  unfold gramAddress
  rw [Nat.mul_add, Nat.shiftRight_add]
  change ((0 : Nat) >>> (10 * m)) % 1024 = 0
  rw [Nat.zero_shiftRight]

private theorem gram_comm_of (t : Nat → Nat) (rows : List Row)
    (h : ∀ x y : Key, gramFast t x.val y.val = inner rows x y)
    (x y : Nat) : gramFast t x y = gramFast t y x := by
  obtain ⟨i,hi⟩ := gram_representative x
  obtain ⟨j,hj⟩ := gram_representative y
  have comm : gramFast t i.val j.val = gramFast t j.val i.val := by
    rw [h, h]
    unfold inner
    congr 1
    apply List.map_congr_left
    intro r _
    exact mul_right_comm _ _ _
  unfold gramFast gramGroup gramSlot
  rw [hi,hj]
  exact comm

theorem sqFast_comm (x y : Nat) : sqFast x y = sqFast y x :=
  gram_comm_of sqTable squares sqFast_eq x y

theorem plFast_comm (x y : Nat) : plFast x y = plFast y x :=
  gram_comm_of plTable plain plFast_eq x y

theorem snFast_comm (x y : Nat) : snFast x y = snFast y x :=
  gram_comm_of snTable signedRows snFast_eq x y

end Six
