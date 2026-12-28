import Helpers.GramAverage
/-! Exact decomposition of the local integer objective into positive tests.
In particular, the condition selecting signed characters is fixed throughout
a pair of translations. -/
open Daykin Finset
noncomputable section


namespace Six

def penalty (r : ℝ) (t : Tally) : ℝ := (t.1 : ℝ) - r * (t.2 : ℝ)

lemma combine_eq (k l : Key) (sy sz A B : ℤ) (r : ℝ) :
    penalty r (combine k l sy sz A B) =
     128 * form squares k l 1 0 + 4 * form plain k l (2 * sz) (2 * sy - 4 - r) +
       (2 * (A : ℝ) * (inner signedRows k l : ℝ) +
        (2 * (sy : ℝ) - 4 - r) * B * (inner signedRows k k : ℝ)) := by
  simp only [penalty,combine,sqG_eq,plG_eq,snG_eq,form]
  push_cast
  ring

variable {ι : Type}
def eligible (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (c : V) : Bool :=
  outside a b c && wave f u (root a b) white c == -wave f u (root a b) white 0

def signedLayer (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (r : ℝ)
    (x y : Cube ι) (c : V) : ℝ :=
  if eligible a b f u c then signedForm a b f u r signedRows c x y else 0

lemma signed_eq (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (r : ℝ)
    (x y : Cube ι) (c : V) :
    let k := label a b f u (first a b) x
    let l := label a b f u (second a b) y
    let p := signedPart a b (cells a b f u x y) c
    2 * (p.1 : ℝ) * (inner signedRows k l : ℝ) +
      diag a b f u r y * p.2 * (inner signedRows k k : ℝ) =
    signedLayer a b f u r x y c := by
  let X := wave f u (first a b) x c
  let Y := wave f u (second a b) y c
  let Z := wave f u (third a b) (x ⊞ y) c
  let k := label a b f u (first a b) x
  let l := label a b f u (second a b) y
  have aux (d : Bool) :
      let p : Tally := if d then (X*Y*Z, X*X) else (0,0)
      2 * (p.1 : ℝ) * (inner signedRows k l : ℝ) +
        diag a b f u r y * p.2 * (inner signedRows k k : ℝ) =
      if d then signedForm a b f u r signedRows c x y else 0 := by
    cases d
    · simp
    · simp [signedForm,form,crossTerm,X,Y,Z,k,l]
      <;> ring
  exact aux (eligible a b f u c)

lemma penalty_eq (a b : V) (f : Cube ι → ℝ) (u : Lin ι) (r : ℝ) (x y : Cube ι) :
    let k := label a b f u (first a b) x
    let l := label a b f u (second a b) y
    penalty r (scoreAt a b (cells a b f u x y)) =
      128 * form squares k l 1 0 +
      4 * form plain k l (crossTerm a b f u 0 x y) (diag a b f u r y) +
      ∑ c, signedLayer a b f u r x y c := by
  dsimp only
  rw [scoreAt,combine_eq]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [Int.cast_sum,mul_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun c _ => signed_eq a b f u r x y c)

variable [DecidableEq ι] [Fintype ι]

lemma layer_total {a b : V} (hab : Valid a b) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) {r : ℝ} (hr : Ray f r) :
    0 ≤ ∑ x, ∑ y, ∑ c, signedLayer a b f u r x y c := by
  have aux (c : V) : 0 ≤ ∑ x, ∑ y, signedLayer a b f u r x y c := by
    cases hh : eligible a b f u c with
    | false => simp [signedLayer,hh]
    | true => simpa only [signedLayer,hh,↓reduceIte] using
        signed_nonneg hab hf u hr signedRows c
  simp_rw [show ∀ x, (∑ y, ∑ c, signedLayer a b f u r x y c) =
      ∑ c, ∑ y, signedLayer a b f u r x y c from fun _ => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun c _ => aux c

theorem pair_nonneg (a b : V) {f : Cube ι → ℝ}
    (hf : Binary f) (u : Lin ι) {r : ℝ} (hr : Ray f r) :
    0 ≤ ∑ x, ∑ y, penalty r (localMark a b (mark f (tilt a b x y u))) := by
  by_cases hab : Valid a b
  · simp only [localMark, if_pos hab, snap_tilt, penalty_eq, sum_add_distrib, ← mul_sum]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (squares_nonneg hab f u squares))
      (mul_nonneg (by norm_num) (plain_nonneg hab hf u hr plain))) (layer_total hab hf u hr)
  · simp [localMark,hab,penalty]

end Six
