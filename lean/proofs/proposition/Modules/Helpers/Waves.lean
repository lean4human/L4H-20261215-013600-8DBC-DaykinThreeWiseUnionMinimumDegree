import Helpers.Pullback
import Helpers.Slices6
/-! Conditional Walsh sums in the four cells of two forms. -/
noncomputable section
open Finset Daykin


namespace Six
variable {ι : Type}

def zInd (f : Cube ι → ℝ) (x : Cube ι) : ℤ := if f x ≠ 0 then 1 else 0
lemma zInd_cast {f : Cube ι → ℝ} (h : Binary f) (x : Cube ι) :
    (zInd f x : ℝ) = f x := by
  rcases h x with he | he <;> simp [zInd,he]

def wave (f : Cube ι → ℝ) (u : Lin ι) (S : Mark) (x : Cube ι) (c : V) : ℤ :=
  ∑ v, if S v then zInd f (u.val v ⊞ x) * sgn c v else 0

def cells (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (x y : Cube ι) (c : V) : Four :=
  ⟨wave f u (root a b) white c, wave f u (first a b) x c, wave f u (second a b) y c,
   wave f u (third a b) (x ⊞ y) c⟩

lemma part_shift (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (x y z : Cube ι) (S : Mark)
    (h : ∀ v, S v = true → translateGate (bit a v) x ⊞ translateGate (bit b v) y = z) (c : V) :
    part S (mark f (tilt a b x y u)) c = wave f u S z c := by
  unfold part wave
  apply sum_congr rfl
  intro v _
  cases he : S v with
  | false => simp
  | true => simp [ind,mark,tilt_val,join_assoc,h v he,zInd]

theorem snap_tilt (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (x y : Cube ι) :
    snap a b (mark f (tilt a b x y u)) = cells a b f u x y := by
  funext c
  unfold snap cells
  congr 1 <;> apply part_shift <;> intro v hv <;>
    simp [root,first,second,third] at hv <;> simp [translateGate,hv.1,hv.2]

lemma wave_shift (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (w : V)
    (hw : third a b w = true) (y : Cube ι) (c : V) :
    wave f u (second a b) y c = sgn c w * wave f u (first a b) (y ⊞ u.val w) c := by
  unfold wave
  rw [← Equiv.sum_comp (translate w) (fun v => if second a b v then
      zInd f (u.val v ⊞ y) * sgn c v else 0),mul_sum]
  apply sum_congr rfl
  intro v _
  have hh : u.val v ⊞ u.val w ⊞ y = u.val v ⊞ (y ⊞ u.val w) := by
    rw [join_assoc,join_comm (u.val w) y]
  simp only [show (translate w) v = v ⊹ w from rfl, first_second hw,map_add,hh,sgn_add]
  split <;> ring

lemma natAbs_sign (c w : V) (z : ℤ) : (sgn c w * z).natAbs = z.natAbs := by
  unfold sgn
  split <;> simp

lemma profile_shift (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (w : V)
    (hw : third a b w = true) (y : Cube ι) (R : V → ℤ) :
    profile R (wave f u (second a b) y) =
      profile R (wave f u (first a b) (y ⊞ u.val w)) := by
  simp only [profile,profile2,momentCode2,momentsN,gate,wave_shift a b f u w hw,sgn_zero,one_mul,natAbs_sign]

theorem cast_wave {f : Cube ι → ℝ} (hf : Binary f) (u : Lin ι) (S : Mark)
    (x : Cube ι) (c : V) :
    (wave f u S x c : ℝ) = ∑ v, if S v then (sgn c v : ℝ) * f (x ⊞ u.val v) else 0 := by
  simp only [wave,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_mul,zInd_cast hf]
  apply sum_congr rfl
  intro v _
  rw [join_comm x,mul_comm]

end Six
