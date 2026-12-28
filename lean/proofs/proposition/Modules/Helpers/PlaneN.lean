import Helpers.CalcP
import Helpers.FastDir
import Helpers.CosetBase
open Finset
namespace Six
abbrev Bill := Nat × Nat

def dirBill (k l sy sz a b : Nat) : Bill :=
  (dirPos k l sy sz a b,dirNeg k l sy sz a b)
def wayBill (k l m s t u a xx yy zz : Nat) : Bill :=
  dirBill k l t u a xx + dirBill l k s u a yy +
  dirBill m l t s a zz + dirBill l m u s a yy +
  dirBill m k s t a zz + dirBill k m u t a xx

def packedBill (a b : V) (r x y z : Nat) : Bill :=
  let v := cosetStats a b r x y z
  wayBill (packedKey r x) (packedKey r y) (packedKey r z)
    (x % 1024) (y % 1024) (z % 1024)
    (v % 4294967296) ((v >>> 32) % 4294967296) ((v >>> 64) % 4294967296)
    ((v >>> 96) % 4294967296)

def evalBill (i : Idx) (a b d : V) : Bill :=
  let w := WalshRows.cached i
  let u := fwFast i a
  let v := fwFast i b
  let t := fwFast i d
  packedBill a b (boxR w u v t) (boxX w u v t) (boxY w u v t) (boxZ w u v t)

def blockBill (i : Idx) (s : List (V × V × V)) : Bill :=
  (s.map fun q => evalBill i q.1 q.2.1 q.2.2).sum
def totalBill (i : Idx) := blockBill i planesStatic

end Six
