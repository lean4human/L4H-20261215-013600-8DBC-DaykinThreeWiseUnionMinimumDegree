import Helpers.CalcP
import Helpers.ScoreSym
open Finset
namespace Six

lemma statsOf (X Y Z : V → Int) (s : Finset V) :
    (∑ i ∈ s, item (X i) (Y i) (Z i)) =
      (∑ i ∈ s, X i * Y i * Z i, ∑ i ∈ s, X i * X i, ∑ i ∈ s, Y i * Y i,
       ∑ i ∈ s, Z i * Z i) := by
  induction s using Finset.induction_on with
  | empty => simp [show (0:Stats) = (0,0,0,0) by rfl]
  | insert i s hi ih => rw [sum_insert hi,ih,sum_insert hi,sum_insert hi,sum_insert hi,sum_insert hi]; rfl

lemma statSnap (B : Mark) (a b : V) (h : Valid a b) :
    let T := snap a b B
    signedStats a b (packI fun c => (T c).r) (packI fun c => (T c).x)
      (packI fun c => (T c).y) (packI fun c => (T c).z) =
    (∑ c, (signedPart a b T c).1,
     ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).x * (T c).x else 0,
     ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).y * (T c).y else 0,
     ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).z * (T c).z else 0) := by
  have bnd := snap_bounds B a b
  dsimp only
  rw [signedStats_eq _ _ h _ _ _ _ (fun c => (bnd c).1) (fun c => (bnd c).2.1)
      (fun c => (bnd c).2.2.1) (fun c => (bnd c).2.2.2), statsOf]
  simp only [picked,sum_filter,signedPart]
  congr 1
  refine sum_congr rfl (fun c _ => ?_)
  split <;> rfl

lemma asInt_eq (x : V → Int) (h : ∀ c, -64 ≤ x c ∧ x c ≤ 64) :
    asInt (packI x) = x 0 := by
  rw [asInt,packI_mod x h]
  have := h 0
  omega

def hexPair (B : Mark) (a b d : V) : Tally :=
  localMark a b B + localMark b a B + localMark a d B + localMark d a B +
  localMark b d B + localMark d b B

lemma boxProof (B : Mark) (a b : V) (h : Valid a b) :
    let T := snap a b B
    planeCalc a b (packI fun c => (T c).r) (packI fun c => (T c).x)
      (packI fun c => (T c).y) (packI fun c => (T c).z) = hexPair B a b (a ⊹ b) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := localMark_six B a b h
  have bnd := snap_bounds B a b
  have hr := fun c => (bnd c).1
  have hx := fun c => (bnd c).2.1
  have hy := fun c => (bnd c).2.2.1
  have hz := fun c => (bnd c).2.2.2
  dsimp only
  rw [planeCalc,packedKey_eq _ _ hr hx,packedKey_eq _ _ hr hy,packedKey_eq _ _ hr hz,
    asInt_eq _ hx,asInt_eq _ hy,asInt_eq _ hz,statSnap B a b h,
    hexPair,h₁,h₂,h₆,h₄,h₃,h₅]
  rfl

lemma boxEval (i : Idx) (a b d : V) (h : (a,b,d) ∈ planesStatic) :
    planeEval i a b d = hexPair (reprB i) a b d := by
  obtain ⟨hv,_,_,rfl⟩ := valid_static _ _ _ h
  have fw (x : V) : fwFast i x = walP (reprB i) x := fwFast_eq i x
  have f0 : WalshRows.cached i = walP (reprB i) 0 := by
    simp only [walP, plus_zero, WalshRows.cache_eq]
  simp only [planeEval,fw,f0,boxR_eq,boxX_eq,boxY_eq,boxZ_eq]
  exact boxProof (reprB i) a b hv

lemma map_tally (g : V × V × V → Tally) (s : List (V × V × V)) :
    (s.map g).sum = ((s.map fun p => (g p).1).sum,(s.map fun p => (g p).2).sum) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]; rfl

theorem tally_eq (i : Idx) : tally i = fastTotal (reprB i) := by
  let B := reprB i
  have hv (a b : V) (h : ¬Valid a b) : localMark a b B = (0,0) := ite_eq_right h
  have hp : (planesStatic.map fun p => planeEval i p.1 p.2.1 p.2.2) =
      (planesStatic.map fun p => hexPair B p.1 p.2.1 p.2.2) :=
    List.map_congr_left (fun ⟨a,b,d⟩ h => boxEval i a b d h)
  rw [tally,roll,hp,map_tally,total_eq]
  change _ = (score B,energy B)
  unfold score energy
  rw [sum_planes_static (fun a b => (localMark a b B).1) (fun a b h => by rw [hv a b h]),
      sum_planes_static (fun a b => (localMark a b B).2) (fun a b h => by rw [hv a b h])]
  rfl

end Six
