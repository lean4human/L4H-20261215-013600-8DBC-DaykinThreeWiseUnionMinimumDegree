import Helpers.Action
open Finset
namespace Six

def planeRow (a : V) : List (V × V × V) :=
  ((List.finRange 64).filter (fun b => decide (a < b ∧ b < a ⊹ b))).map
    (fun b => (a,b,a ⊹ b))

def planes : List (V × V × V) := (List.finRange 64).flatMap planeRow

lemma plane_row_sum (f : V → V → V → Int) (a : V) :
    ((planeRow a).map (fun p => f p.1 p.2.1 p.2.2)).sum =
    ∑ b : V, if a < b ∧ b < a ⊹ b then f a b (a ⊹ b) else 0 := by
  unfold planeRow
  rw [List.map_map, ← List.sum_toFinset _ ((List.nodup_finRange 64).filter _),
    List.toFinset_filter, List.toFinset_finRange, sum_filter]
  simp only [decide_eq_true_eq,Function.comp_apply]

lemma plane_flatSum (f : V → V → V → Int) (a : List V) :
    ((a.flatMap planeRow).map (fun p => f p.1 p.2.1 p.2.2)).sum =
    (a.map (fun i => ∑ b : V, if i < b ∧ b < i ⊹ b then f i b (i ⊹ b) else 0)).sum := by
  induction a with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,plane_row_sum,List.map_cons,
      List.sum_cons]

def pickP (f : V → V → V → Int) (a b : V) : Int :=
  if a < b ∧ b < a ⊹ b then f a b (a ⊹ b) else 0

lemma plane_sum_map (f : V → V → V → Int) :
    (planes.map (fun p => f p.1 p.2.1 p.2.2)).sum = ∑ a, ∑ b, pickP f a b := by
  rw [planes, plane_flatSum, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  rfl

lemma order_six (a b d : V) (v : Int)
    (h : a = b ∨ a = d ∨ b = d → v = 0) :
    v = (if a < b ∧ b < d then v else 0) + (if b < a ∧ a < d then v else 0) +
      (if a < d ∧ d < b then v else 0) + (if b < d ∧ d < a then v else 0) +
      (if d < a ∧ a < b then v else 0) + (if d < b ∧ b < a then v else 0) := by
  by_cases hn : a = b ∨ a = d ∨ b = d
  · simp [h hn]
  rcases lt_trichotomy a b with hab | hab | hab
  · rcases lt_trichotomy b d with hbd | hbd | hbd
    · simp [hab,hbd,lt_trans hab hbd,not_lt_of_ge hab.le,not_lt_of_ge hbd.le,
        not_lt_of_ge (lt_trans hab hbd).le]
    · exact (hn (Or.inr (Or.inr hbd))).elim
    · rcases lt_trichotomy a d with had | had | had
      · simp [hab,hbd,had,not_lt_of_ge hab.le,not_lt_of_ge hbd.le,not_lt_of_ge had.le]
      · exact (hn (Or.inr (Or.inl had))).elim
      · simp [hab,hbd,had,not_lt_of_ge hab.le,not_lt_of_ge hbd.le,not_lt_of_ge had.le]
  · exact (hn (Or.inl hab)).elim
  · rcases lt_trichotomy a d with had | had | had
    · simp [hab,had,lt_trans hab had,not_lt_of_ge hab.le,not_lt_of_ge had.le,
        not_lt_of_ge (lt_trans hab had).le]
    · exact (hn (Or.inr (Or.inl had))).elim
    · rcases lt_trichotomy b d with hbd | hbd | hbd
      · simp [hab,hbd,had,not_lt_of_ge hab.le,not_lt_of_ge hbd.le,not_lt_of_ge had.le]
      · exact (hn (Or.inr (Or.inr hbd))).elim
      · simp [hab,hbd,had,not_lt_of_ge hab.le,not_lt_of_ge hbd.le,not_lt_of_ge had.le]

lemma six_expand (f : V → V → Int) (h : ∀ a b, ¬ Valid a b → f a b = 0) (a b : V) :
    f a b =
    pickP (fun i j _ => f i j) a b + pickP (fun i j _ => f j i) b a +
    pickP (fun i _ k => f i k) a (a ⊹ b) + pickP (fun i _ k => f k i) b (a ⊹ b) +
    pickP (fun _ j k => f j k) (a ⊹ b) a + pickP (fun _ j k => f k j) (a ⊹ b) b := by
  have hab : a ⊹ (a ⊹ b) = b := by rw [← plus_assoc, plus_self,zero_plus]
  have hba : b ⊹ (a ⊹ b) = a := by rw [plus_comm b, plus_cancel]
  have hda : (a ⊹ b) ⊹ a = b := by rw [plus_comm _ a, hab]
  simp only [pickP,plus_comm b a,hab,hba,hda,plus_cancel]
  apply order_six
  intro hz
  apply h
  rintro ⟨ha,hb,hn⟩
  rcases hz with h1|h1|h1
  · exact hn h1
  · rw [← h1,plus_self] at hab
    exact hb hab.symm
  · rw [← h1,plus_self] at hba
    exact ha hba.symm

lemma swap_xor_sum (g : V → V → Int) :
    (∑ a : V, ∑ b : V, g a (a ⊹ b)) = ∑ a, ∑ b, g a b := by
  apply sum_congr rfl
  intro a _
  simpa only [translate, Equiv.coe_fn_mk, plus_comm _ a] using Equiv.sum_comp (translate a) (g a)

lemma rev_xor_sum (g : V → V → Int) :
    (∑ a : V, ∑ b : V, g b (a ⊹ b)) = ∑ a, ∑ b, g a b := by
  rw [sum_comm]
  simp_rw [show ∀ b, (∑ a, g b (a ⊹ b)) = ∑ a, g b a from
    fun b => Equiv.sum_comp (translate b) (g b)]

lemma xor_rev_sum (g : V → V → Int) :
    (∑ a : V, ∑ b : V, g (a ⊹ b) a) = ∑ a, ∑ b, g a b := by
  exact (swap_xor_sum (fun a b => g b a)).trans sum_comm

lemma xor_swap_sum (g : V → V → Int) :
    (∑ a : V, ∑ b : V, g (a ⊹ b) b) = ∑ a, ∑ b, g a b := by
  exact (rev_xor_sum (fun a b => g b a)).trans sum_comm

theorem sum_planes (f : V → V → Int) (h : ∀ a b, ¬ Valid a b → f a b = 0) :
    ∑ a, ∑ b, f a b =
    (planes.map fun (a,b,d) => f a b + f b a + f a d + f d a + f b d + f d b).sum := by
  have step := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun a _ => sum_congr (s₁ := (univ : Finset V)) rfl (fun b _ => six_expand f h a b))
  simp only [sum_add_distrib] at step
  rw [sum_comm (f := fun a b => pickP (fun i j _ => f j i) b a), swap_xor_sum,
    rev_xor_sum,xor_rev_sum,xor_swap_sum] at step
  rw [step]
  change _ = (planes.map fun p => f p.1 p.2.1 + f p.2.1 p.1 + f p.1 p.2.2 +
    f p.2.2 p.1 + f p.2.1 p.2.2 + f p.2.2 p.2.1).sum
  simp only [List.sum_map_add]
  rw [plane_sum_map (fun i j _ => f i j), plane_sum_map (fun i j _ => f j i),
      plane_sum_map (fun i _ k => f i k), plane_sum_map (fun i _ k => f k i),
      plane_sum_map (fun _ j k => f j k), plane_sum_map (fun _ j k => f k j)]

end Six
