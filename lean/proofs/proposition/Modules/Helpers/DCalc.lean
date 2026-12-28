import Helpers.PackedGram
import Helpers.PackHash
import Helpers.DData
/-! Executable integer score, indexed by ordered pairs of linear forms.
    This module has no dependency on mathlib. -/

namespace Six

abbrev Tally := Int × Int
def sumV (f : V → Int) : Int := ((List.finRange 64).map f).sum
def collectV (f : V → Tally) : Tally :=
  let t := (List.finRange 64).map f
  ((t.map Prod.fst).sum, (t.map Prod.snd).sum)

def fastPop (B : Mark) : Nat :=
  ((List.finRange 64).map (fun x => if B x then (1:Nat) else 0)).sum

def wal (B : Mark) : V → Int :=
  table (fun c => sumV fun v => if B v then sgn c v else 0)

structure Four where
  r : Int
  x : Int
  y : Int
  z : Int

def block (F : V → Int) (a b c : V) : Four :=
  let w := F c
  let u := F (c ⊹ a)
  let v := F (c ⊹ b)
  let t := F (c ⊹ (a ⊹ b))
  ⟨(w+u+v+t)/4,(w-u+v-t)/4,(w+u-v-t)/4,(w-u-v+t)/4⟩

def fastProfile (T : V → Four) (side : Four → Int) : Key :=
  locate2 (919 * side (T 0) + 476 * (T 0).r + sumV fun c => momentCode2 (T c).r (side (T c)))

def signedPart (a b : V) (T : V → Four) (c : V) : Tally :=
  let t := T c
  if outside a b c && t.r == -(T 0).r then
    (t.x*t.y*t.z, t.x*t.x)
  else (0,0)

def combine (k l : Key) (sy sz sumXYZ sumXX : Int) : Tally :=
  let e := 4 * plG k k + sumXX * snG k k
  (128*sqG k l + 8*sz*plG k l + 2*sumXYZ*snG k l + (2*sy-4)*e,e)

def fastLocal (F : V → Int) (a b : V) : Tally :=
  if Valid a b then
    withTable (block F a b) fun T =>
    let k := fastProfile T Four.x
    let l := fastProfile T Four.y
    let s := collectV (signedPart a b T)
    combine k l (T 0).y (T 0).z s.1 s.2
  else (0,0)

def fastTotal (B : Mark) : Tally :=
  withTable (wal B) fun F =>
  collectV fun a => collectV (fastLocal F a)

def inHalf (B : Mark) : Bool :=
  (List.finRange 64).any fun c => (List.finRange 64).all fun v => !B v || bit c v

def passed (B : Mark) : Bool :=
  let t := fastTotal B
  decide (t.1 ≤ 0) && decide (0 ≤ t.2) &&
    (decide (t.1 < 0) || decide (0 < t.2) || fastPop B == 0 || fastPop B == 32) &&
    (decide (t.1 < 0) || fastPop B == 20 || inHalf B)

def verifyReps (ids : List Idx) : Bool := ids.all fun i => passed (reprB i)
end Six
