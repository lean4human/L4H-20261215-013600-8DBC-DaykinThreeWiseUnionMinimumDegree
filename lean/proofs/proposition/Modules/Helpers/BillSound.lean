import Helpers.CalcSound
import Helpers.Glue
import Helpers.Coset
open Finset
namespace Six
theorem bias_add (p q : Bill) : billInt (p+q) = billInt p + billInt q := by
  simp only [billInt,Prod.fst_add,Prod.snd_add,Nat.cast_add]
  omega
theorem bias_dir (k l y z a b : Nat) (t s : Int)
    (ht : (a:Int) = t + 16777216) (hs : (b:Int) = s) :
    billInt (dirBill k l (y%1024) (z%1024) a b) = (oneDir k l (asInt y) (asInt z) t s).1 := by
  simp only [dirBill,billInt,dir_eq,ht,hs,add_sub_cancel_right]
  rfl
lemma bias_way (k l m x y z w : Nat) (s : Stats) (hw : FastStatsSpec w s) :
    billInt (wayBill k l m (x%1024) (y%1024) (z%1024)
       (w%4294967296) ((w >>> 32)%4294967296) ((w >>> 64)%4294967296)
       ((w >>> 96)%4294967296)) =
    (sixWay k l m (asInt x) (asInt y) (asInt z) s).1 := by
  simp only [wayBill,sixWay,bias_add,Prod.fst_add,Nat.shiftRight_eq_div_pow]
  rw [bias_dir _ _ _ _ _ _ _ _ hw.xyz hw.xx,
      bias_dir _ _ _ _ _ _ _ _ hw.xyz hw.yy,
      bias_dir _ _ _ _ _ _ _ _ hw.xyz hw.zz,
      bias_dir _ _ _ _ _ _ _ _ hw.xyz hw.yy,
      bias_dir _ _ _ _ _ _ _ _ hw.xyz hw.zz,
      bias_dir _ _ _ _ _ _ _ _ hw.xyz hw.xx]
lemma bias_plane (i : Idx) (a b d : V) (h : (a,b,d) ∈ planesStatic) :
    billInt (evalBill i a b d) = (planeEval i a b d).1 := by
  obtain ⟨hv,_,_,rfl⟩ := valid_static _ _ _ h
  have fw (x : V) : fwFast i x = walP (reprB i) x := fwFast_eq i x
  have f0 : WalshRows.cached i = walP (reprB i) 0 := by
    simp only [walP, plus_zero, WalshRows.cache_eq]
  simp only [evalBill,planeEval,fw,f0,boxR_eq,boxX_eq,boxY_eq,boxZ_eq]
  exact bias_way _ _ _ _ _ _ _ _ (cosetStats_eq (reprB i) a b hv)
lemma block_to_roll (i : Idx) (s : List (V × V × V)) (h : ∀ p ∈ s, p ∈ planesStatic) :
    billInt (blockBill i s) = (roll i s).1 := by
  unfold blockBill roll
  induction s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b,d⟩
    rw [List.map_cons,List.sum_cons,bias_add,List.map_cons,List.sum_cons,Prod.fst_add]
    exact congrArg₂ (· + ·) (bias_plane i a b d (h _ List.mem_cons_self))
      (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))
theorem net_score (i : Idx) : net i = score (reprB i) := by
  rw [net_eq, totalBill,block_to_roll i _ (fun p hp => hp)]
  change (tally i).1 = _
  rw [tally_eq,total_eq]

end Six
