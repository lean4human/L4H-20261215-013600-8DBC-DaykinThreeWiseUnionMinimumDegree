import Helpers.Sparse
import Helpers.PackBox
import Helpers.PackPlaneData
import Helpers.WalshFast
open Finset
namespace Six

def asInt (x : Nat) : Int := (x % 1024 : Nat) - (64:Int)

def oneDir (k l : Nat) (sy sz xyz xx : Int) : Tally :=
  let e := 4 * plFast k k + xx * snFast k k
  (128*sqFast k l + 8*sz*plFast k l + 2*xyz*snFast k l + (2*sy-4)*e,e)

def sixWay (k l m : Nat) (s t u : Int) (v : Stats) : Tally :=
  oneDir k l t u v.1 v.2.1 + oneDir l k s u v.1 v.2.2.1 +
  oneDir m l t s v.1 v.2.2.2 + oneDir l m u s v.1 v.2.2.1 +
  oneDir m k s t v.1 v.2.2.2 + oneDir k m u t v.1 v.2.1

def planeCalc (a b : V) (r x y z : Nat) : Tally :=
  sixWay (packedKey r x) (packedKey r y) (packedKey r z)
    (asInt x) (asInt y) (asInt z) (signedStats a b r x y z)

def planeEval (i : Idx) (a b d : V) : Tally :=
  let w := WalshRows.cached i
  let u := fwFast i a
  let v := fwFast i b
  let t := fwFast i d
  planeCalc a b (boxR w u v t) (boxX w u v t) (boxY w u v t) (boxZ w u v t)

def roll (i : Idx) (ps : List (V × V × V)) : Tally :=
  (ps.map fun q => planeEval i q.1 q.2.1 q.2.2).sum
def tally (i : Idx) : Tally := roll i planesStatic
end Six
