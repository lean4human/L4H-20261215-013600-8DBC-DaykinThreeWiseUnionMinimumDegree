import Helpers.Batches
namespace Six

def ceilingK (i : Idx) : Int :=
  if i = 0 ∨ i = 10 ∨ i = 38 ∨ i = 527 ∨ i = 533 ∨ i = 538 then 0 else -1

def Good (i : Idx) := net i ≤ ceilingK i

theorem batchProof (i : Idx) {a b c d e f g h : Int}
    (p0 : sub0 i = a) (p1 : sub1 i = b) (p2 : sub2 i = c) (p3 : sub3 i = d)
    (p4 : sub4 i = e) (p5 : sub5 i = f) (p6 : sub6 i = g) (p7 : sub7 i = h)
    (hc : a + b + c + d + e + f + g + h ≤ ceilingK i) : Good i := by
  unfold Good net
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  exact hc

def AllGood (s : List Idx) : Prop := ∀ i ∈ s, Good i

lemma allNil : AllGood [] := by simp [AllGood]

lemma allCons {i : Idx} {s : List Idx} (h : Good i) (hs : AllGood s) : AllGood (i::s) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | H
  · exact h
  · exact hs j H

lemma allAppend {s t : List Idx} (hs : AllGood s) (ht : AllGood t) : AllGood (s ++ t) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hs i h
  · exact ht i h
end Six
