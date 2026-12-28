import Helpers.Sparse

/-!
Sparse statistics in one natural number

The four base-2^32 digits are the sum of xyz biased by 2^24 and
the three sums of squares. Each of 64 recursion slots contributes
2^18 to the bias, even when it is not used for a selected point.
The proof tracks a linear combination over the integers until the
last step, where the bounds ensure that no digit carries.
-/
open Finset
namespace Six

def fastSquare (x : Nat) : Nat := x*x + 4096 - 128*x

def fastItem (x y z : Nat) : Nat :=
  x*y*z + 4096*(x+y+z) - 64*(x*y + (x+y)*z) +
    4294967296*(fastSquare x + 4294967296*(fastSquare y + 4294967296*fastSquare z))

def fastGather (x y z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m =>
    if m == 0 then (n+1)*262144 else
      let q := dropLow m
      let d := m-q
      fastItem (x/d%1024) (y/d%1024) (z/d%1024) + fastGather x y z n q

def fastStats (a b : V) (r x y z : Nat) : Nat :=
  fastGather x y z 64 (pickMask a b r)

namespace PackedStats

structure Invariant (n w : Nat) (s : Stats) : Prop where
  code : (w : Int) = s.1 + 262144*n +
    4294967296*(s.2.1 + 4294967296*(s.2.2.1 + 4294967296*s.2.2.2))
  xyz : -262144*n ≤ s.1 ∧ s.1 ≤ 262144*n
  xx : 0 ≤ s.2.1 ∧ s.2.1 ≤ 4096*n
  yy : 0 ≤ s.2.2.1 ∧ s.2.2.1 ≤ 4096*n
  zz : 0 ≤ s.2.2.2 ∧ s.2.2.2 ≤ 4096*n

theorem empty (n : Nat) : Invariant n (n*262144) 0 := by
  constructor <;> simp
  omega

theorem merge {n w u : Nat} {s t : Stats} (h : Invariant 1 w s) (g : Invariant n u t) :
    Invariant (n+1) (w+u) (s+t) := by
  rcases h with ⟨he, h₀, h₁, h₂, h₃⟩
  rcases g with ⟨ge, g₀, g₁, g₂, g₃⟩
  constructor <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

private theorem square_bounds (x : Int) (hx : -64 ≤ x ∧ x ≤ 64) :
    0 ≤ x*x ∧ x*x ≤ 4096 := by
  have h : |x| ≤ 64 := abs_le.mpr hx
  have hh := mul_le_mul h h (abs_nonneg _) (by decide)
  rw [← abs_mul] at hh
  exact ⟨mul_self_nonneg x, (abs_le.mp hh).2⟩

private theorem product_bounds (x y z : Int) (hx : -64 ≤ x ∧ x ≤ 64)
    (hy : -64 ≤ y ∧ y ≤ 64) (hz : -64 ≤ z ∧ z ≤ 64) :
    -262144 ≤ x*y*z ∧ x*y*z ≤ 262144 := by
  apply abs_le.mp
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (abs_le.mpr hx) (abs_le.mpr hy) (abs_nonneg _) (by decide))
    (abs_le.mpr hz) (abs_nonneg _) (by decide)

private theorem square_ok (x : Nat) (u : Int) (h : (x:Int) = u + 64) :
    (fastSquare x : Int) = u*u := by
  have he : ((x*x+4096 : Nat):Int) - ((128*x : Nat):Int) = u*u := by
    push_cast
    rw [h]
    ring
  have hu := mul_self_nonneg u
  unfold fastSquare
  rw [Int.ofNat_sub (by omega), he]

private theorem product_ok (x y z : Nat) (u v t : Int)
    (hu : (x:Int) = u + 64) (hv : (y:Int) = v + 64) (ht : (z:Int) = t + 64)
    (hl : -262144 ≤ u*v*t) :
    ((x*y*z + 4096*(x+y+z) - 64*(x*y + (x+y)*z) : Nat):Int) = u*v*t + 262144 := by
  have he : ((x*y*z + 4096*(x+y+z) : Nat):Int) - ((64*(x*y + (x+y)*z) : Nat):Int) =
      u*v*t + 262144 := by
    push_cast
    rw [hu, hv, ht]
    ring
  rw [Int.ofNat_sub (by omega), he]

theorem single (x y z : Nat) (u v t : Int)
    (hu : -64 ≤ u ∧ u ≤ 64) (hv : -64 ≤ v ∧ v ≤ 64) (ht : -64 ≤ t ∧ t ≤ 64)
    (hx : (x:Int) = u + 64) (hy : (y:Int) = v + 64) (hz : (z:Int) = t + 64) :
    Invariant 1 (fastItem x y z) (item u v t) := by
  have hp := product_bounds u v t hu hv ht
  refine ⟨?_, by simpa [item] using hp, by simpa [item] using square_bounds u hu,
    by simpa [item] using square_bounds v hv, by simpa [item] using square_bounds t ht⟩
  unfold fastItem
  rw [Nat.cast_add, product_ok x y z u v t hx hy hz hp.1]
  simp only [Nat.cast_add, Nat.cast_mul, square_ok _ _ hx, square_ok _ _ hy, square_ok _ _ hz,
    Nat.cast_ofNat, item, Nat.cast_one, mul_one]

private theorem digit (X : V → Int) (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64) (i : V) :
    ((packI X / 1024^i.val % 1024 : Nat) : Int) = X i + 64 := by
  have h := readLane_eq X hx i
  unfold readLane at h
  omega

theorem gather_ok (X Y Z : V → Int) (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64)
    (hy : ∀ i, -64 ≤ Y i ∧ Y i ≤ 64) (hz : ∀ i, -64 ≤ Z i ∧ Z i ≤ 64)
    (n : Nat) (s : Finset V) :
    Invariant n (fastGather (packI X) (packI Y) (packI Z) n (pword s))
      (gather (packI X) (packI Y) (packI Z) n (pword s)) := by
  induction n generalizing s with
  | zero => exact empty 0
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with he | he
    · subst s
      simpa [fastGather, gather, pword] using empty (n+1)
    obtain ⟨i, hi, hq, hd⟩ := pword_step s he
    have h0 : pword s ≠ 0 := by rw [hd]; exact Nat.ne_of_gt (by positivity)
    have h1 : pword s - dropLow (pword s) = 1024^i.val := by rw [hq, hd, Nat.add_sub_cancel]
    rw [fastGather, gather, ite_eq_right (by simpa using h0), ite_eq_right (by simpa using h0)]
    dsimp only
    rw [h1, hq, readLane_eq X hx, readLane_eq Y hy, readLane_eq Z hz]
    exact merge (single _ _ _ _ _ _ (hx i) (hy i) (hz i)
      (digit X hx i) (digit Y hy i) (digit Z hz i)) (ih (s.erase i))

end PackedStats

structure FastStatsSpec (w : Nat) (s : Stats) : Prop where
  xyz : ((w % 4294967296 : Nat) : Int) = s.1 + 16777216
  xx : ((w / 4294967296 % 4294967296 : Nat) : Int) = s.2.1
  yy : ((w / 18446744073709551616 % 4294967296 : Nat) : Int) = s.2.2.1
  zz : ((w / 79228162514264337593543950336 % 4294967296 : Nat) : Int) = s.2.2.2
  xyz_bounds : -16777216 ≤ s.1 ∧ s.1 ≤ 16777216
  xx_bounds : 0 ≤ s.2.1 ∧ s.2.1 ≤ 262144
  yy_bounds : 0 ≤ s.2.2.1 ∧ s.2.2.1 ≤ 262144
  zz_bounds : 0 ≤ s.2.2.2 ∧ s.2.2.2 ≤ 262144
  word_lt : w < 340282366920938463463374607431768211456

theorem PackedStats.decode {w : Nat} {s : Stats} (h : Invariant 64 w s) :
    FastStatsSpec w s := by
  rcases h with ⟨he, h₀, h₁, h₂, h₃⟩
  constructor <;> omega

theorem fastStats_eq (a b : V) (h : Valid a b) (R X Y Z : V → Int)
    (hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64) (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64)
    (hy : ∀ i, -64 ≤ Y i ∧ Y i ≤ 64) (hz : ∀ i, -64 ≤ Z i ∧ Z i ≤ 64) :
    FastStatsSpec (fastStats a b (packI R) (packI X) (packI Y) (packI Z))
      (signedStats a b (packI R) (packI X) (packI Y) (packI Z)) := by
  unfold fastStats signedStats
  rw [pickMask_eq a b h R hr]
  exact PackedStats.decode (PackedStats.gather_ok X Y Z hx hy hz 64 (picked a b R))


theorem FastStatsSpec.nat_bounds {w : Nat} {s : Stats} (h : FastStatsSpec w s) :
    w % 4294967296 ≤ 33554432 ∧
    w / 4294967296 % 4294967296 ≤ 262144 ∧
    w / 18446744073709551616 % 4294967296 ≤ 262144 ∧
    w / 79228162514264337593543950336 % 4294967296 ≤ 262144 := by
  rcases h with ⟨h₀,h₁,h₂,h₃,b₀,b₁,b₂,b₃,_⟩
  omega


end Six
