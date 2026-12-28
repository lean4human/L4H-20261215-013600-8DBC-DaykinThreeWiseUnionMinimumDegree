import Helpers.Slices6

/-!
The six ordered bases for a two-dimensional space

The root cell is fixed. The three other cells, labelled x, y, z,
are permuted. Thus the six scores require three profiles, three
restricted sums of squares and one restricted sum of products.
The snap and signed identities hold even for degenerate pairs.
-/
open Finset
namespace Six

theorem snap_swap (B : Mark) (a b c : V) :
    snap b a B c =
      ⟨(snap a b B c).r, (snap a b B c).y, (snap a b B c).x, (snap a b B c).z⟩ := by
  have hr : root b a = root a b := by funext v; exact Bool.and_comm _ _
  have hx : first b a = second a b := by funext v; exact Bool.and_comm _ _
  have hy : second b a = first a b := by funext v; exact Bool.and_comm _ _
  have hz : third b a = third a b := by funext v; exact Bool.and_comm _ _
  simp only [snap, hr, hx, hy, hz]

theorem snap_cycle (B : Mark) (a b c : V) :
    snap b (a ⊹ b) B c =
      ⟨(snap a b B c).r, (snap a b B c).z, (snap a b B c).x, (snap a b B c).y⟩ := by
  have hr : root b (a ⊹ b) = root a b := by
    funext v
    simp only [root, bit_add_left]
    cases bit a v <;> cases bit b v <;> rfl
  have hx : first b (a ⊹ b) = third a b := by
    funext v
    simp only [first, third, bit_add_left]
    cases bit a v <;> cases bit b v <;> rfl
  have hy : second b (a ⊹ b) = first a b := by
    funext v
    simp only [second, first, bit_add_left]
    cases bit a v <;> cases bit b v <;> rfl
  have hz : third b (a ⊹ b) = second a b := by
    funext v
    simp only [third, second, bit_add_left]
    cases bit a v <;> cases bit b v <;> rfl
  simp only [snap, hr, hx, hy, hz]

private theorem cancel_left_pair (a b : V) : b ⊹ (a ⊹ b) = a := by
  rw [plus_comm, plus_cancel]

theorem snap_cycle2 (B : Mark) (a b c : V) :
    snap (a ⊹ b) a B c =
      ⟨(snap a b B c).r, (snap a b B c).y, (snap a b B c).z, (snap a b B c).x⟩ := by
  have h := snap_cycle B b (a ⊹ b) c
  rw [cancel_left_pair, snap_cycle B a b c] at h
  exact h

theorem snap_swap_cycle (B : Mark) (a b c : V) :
    snap (a ⊹ b) b B c =
      ⟨(snap a b B c).r, (snap a b B c).x, (snap a b B c).z, (snap a b B c).y⟩ := by
  rw [snap_swap B b (a ⊹ b), snap_cycle B a b]

theorem snap_swap_cycle2 (B : Mark) (a b c : V) :
    snap a (a ⊹ b) B c =
      ⟨(snap a b B c).r, (snap a b B c).z, (snap a b B c).y, (snap a b B c).x⟩ := by
  rw [snap_swap B (a ⊹ b) a, snap_cycle2 B a b]

theorem outside_swap (a b c : V) : outside b a c = outside a b c := by
  apply Bool.eq_iff_iff.mpr
  simp [outside, plus_comm b a, and_assoc, and_left_comm, and_comm]

theorem outside_cycle (a b c : V) : outside b (a ⊹ b) c = outside a b c := by
  apply Bool.eq_iff_iff.mpr
  simp [outside, cancel_left_pair, and_assoc, and_left_comm, and_comm]

theorem outside_cycle2 (a b c : V) : outside (a ⊹ b) a c = outside a b c := by
  have h := outside_cycle b (a ⊹ b) c
  rw [cancel_left_pair, outside_cycle a b] at h
  exact h

theorem outside_swap_cycle (a b c : V) : outside (a ⊹ b) b c = outside a b c := by
  rw [outside_swap b (a ⊹ b), outside_cycle a b]

theorem outside_swap_cycle2 (a b c : V) : outside a (a ⊹ b) c = outside a b c := by
  rw [outside_swap (a ⊹ b) a, outside_cycle2 a b]

theorem signed_permutation (a b u v : V) (T U : V → Four) (X Y Z : Four → Int)
    (hs : ∀ c, U c = ⟨(T c).r, X (T c), Y (T c), Z (T c)⟩)
    (ho : ∀ c, outside u v c = outside a b c)
    (hp : ∀ t : Four, X t * Y t * Z t = t.x * t.y * t.z) :
    (∑ c, (signedPart u v U c).1) = (∑ c, (signedPart a b T c).1) ∧
    (∑ c, (signedPart u v U c).2) =
      ∑ c, if outside a b c && (T c).r == -(T 0).r then X (T c) * X (T c) else 0 := by
  constructor <;> apply sum_congr rfl <;> intro c _ <;>
    simp only [signedPart, hs, ho, hp] <;> split <;> rfl

theorem scoreAt_permutation (a b u v : V) (T U : V → Four) (X Y Z : Four → Int)
    (hs : ∀ c, U c = ⟨(T c).r, X (T c), Y (T c), Z (T c)⟩)
    (ho : ∀ c, outside u v c = outside a b c)
    (hp : ∀ t : Four, X t * Y t * Z t = t.x * t.y * t.z) :
    scoreAt u v U =
      combine (profile (fun c => (T c).r) (fun c => X (T c)))
        (profile (fun c => (T c).r) (fun c => Y (T c))) (Y (T 0)) (Z (T 0))
        (∑ c, (signedPart a b T c).1)
        (∑ c, if outside a b c && (T c).r == -(T 0).r then X (T c) * X (T c) else 0) := by
  obtain ⟨h₁, h₂⟩ := signed_permutation a b u v T U X Y Z hs ho hp
  rw [scoreAt, h₁, h₂]
  simp only [hs]


theorem signed_id_sq (B : Mark) (a b : V) :
    (∑ c, (signedPart a b (snap a b B) c).2) =
      ∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
        (snap a b B c).x * (snap a b B c).x else 0 :=
  (signed_permutation a b a b (snap a b B) (snap a b B)
    Four.x Four.y Four.z (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2

theorem scoreAt_id (B : Mark) (a b : V) :
    scoreAt a b (snap a b B) =
      combine (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).x))
        (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).y))
        (snap a b B 0).y (snap a b B 0).z (∑ c, (signedPart a b (snap a b B) c).1)
        (∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
          (snap a b B c).x * (snap a b B c).x else 0) :=
  scoreAt_permutation a b a b (snap a b B) (snap a b B)
    Four.x Four.y Four.z (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem signed_swap (B : Mark) (a b : V) :
    (∑ c, (signedPart b a (snap b a B) c).1) =
      ∑ c, (signedPart a b (snap a b B) c).1 :=
  (signed_permutation a b b a (snap a b B) (snap b a B)
    Four.y Four.x Four.z (snap_swap B a b) (outside_swap a b) (by intro t; ac_rfl)).1

theorem signed_swap_sq (B : Mark) (a b : V) :
    (∑ c, (signedPart b a (snap b a B) c).2) =
      ∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
        (snap a b B c).y * (snap a b B c).y else 0 :=
  (signed_permutation a b b a (snap a b B) (snap b a B)
    Four.y Four.x Four.z (snap_swap B a b) (outside_swap a b) (by intro t; ac_rfl)).2

theorem scoreAt_swap (B : Mark) (a b : V) :
    scoreAt b a (snap b a B) =
      combine (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).y))
        (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).x))
        (snap a b B 0).x (snap a b B 0).z (∑ c, (signedPart a b (snap a b B) c).1)
        (∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
          (snap a b B c).y * (snap a b B c).y else 0) :=
  scoreAt_permutation a b b a (snap a b B) (snap b a B)
    Four.y Four.x Four.z (snap_swap B a b) (outside_swap a b) (by intro t; ac_rfl)

theorem signed_cycle (B : Mark) (a b : V) :
    (∑ c, (signedPart b (a ⊹ b) (snap b (a ⊹ b) B) c).1) =
      ∑ c, (signedPart a b (snap a b B) c).1 :=
  (signed_permutation a b b (a ⊹ b) (snap a b B) (snap b (a ⊹ b) B)
    Four.z Four.x Four.y (snap_cycle B a b) (outside_cycle a b) (by intro t; ac_rfl)).1

theorem signed_cycle_sq (B : Mark) (a b : V) :
    (∑ c, (signedPart b (a ⊹ b) (snap b (a ⊹ b) B) c).2) =
      ∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
        (snap a b B c).z * (snap a b B c).z else 0 :=
  (signed_permutation a b b (a ⊹ b) (snap a b B) (snap b (a ⊹ b) B)
    Four.z Four.x Four.y (snap_cycle B a b) (outside_cycle a b) (by intro t; ac_rfl)).2

theorem scoreAt_cycle (B : Mark) (a b : V) :
    scoreAt b (a ⊹ b) (snap b (a ⊹ b) B) =
      combine (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).z))
        (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).x))
        (snap a b B 0).x (snap a b B 0).y (∑ c, (signedPart a b (snap a b B) c).1)
        (∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
          (snap a b B c).z * (snap a b B c).z else 0) :=
  scoreAt_permutation a b b (a ⊹ b) (snap a b B) (snap b (a ⊹ b) B)
    Four.z Four.x Four.y (snap_cycle B a b) (outside_cycle a b) (by intro t; ac_rfl)

theorem scoreAt_cycle2 (B : Mark) (a b : V) :
    scoreAt (a ⊹ b) a (snap (a ⊹ b) a B) =
      combine (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).y))
        (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).z))
        (snap a b B 0).z (snap a b B 0).x (∑ c, (signedPart a b (snap a b B) c).1)
        (∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
          (snap a b B c).y * (snap a b B c).y else 0) :=
  scoreAt_permutation a b (a ⊹ b) a (snap a b B) (snap (a ⊹ b) a B)
    Four.y Four.z Four.x (snap_cycle2 B a b) (outside_cycle2 a b) (by intro t; ac_rfl)

theorem scoreAt_swap_cycle (B : Mark) (a b : V) :
    scoreAt (a ⊹ b) b (snap (a ⊹ b) b B) =
      combine (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).x))
        (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).z))
        (snap a b B 0).z (snap a b B 0).y (∑ c, (signedPart a b (snap a b B) c).1)
        (∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
          (snap a b B c).x * (snap a b B c).x else 0) :=
  scoreAt_permutation a b (a ⊹ b) b (snap a b B) (snap (a ⊹ b) b B)
    Four.x Four.z Four.y (snap_swap_cycle B a b) (outside_swap_cycle a b) (by intro t; ac_rfl)

theorem scoreAt_swap_cycle2 (B : Mark) (a b : V) :
    scoreAt a (a ⊹ b) (snap a (a ⊹ b) B) =
      combine (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).z))
        (profile (fun c => (snap a b B c).r) (fun c => (snap a b B c).y))
        (snap a b B 0).y (snap a b B 0).x (∑ c, (signedPart a b (snap a b B) c).1)
        (∑ c, if outside a b c && (snap a b B c).r == -(snap a b B 0).r then
          (snap a b B c).z * (snap a b B c).z else 0) :=
  scoreAt_permutation a b a (a ⊹ b) (snap a b B) (snap a (a ⊹ b) B)
    Four.z Four.y Four.x (snap_swap_cycle2 B a b) (outside_swap_cycle2 a b) (by intro t; ac_rfl)

theorem valid_swap (a b : V) (h : Valid a b) : Valid b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem valid_cycle (a b : V) (h : Valid a b) : Valid b (a ⊹ b) := by
  refine ⟨h.2.1, ?_, ?_⟩
  · intro he
    have hh := plus_cancel a b
    rw [he, zero_plus] at hh
    exact h.2.2 hh.symm
  · intro he
    have hh := plus_cancel a b
    rw [← he, plus_self] at hh
    exact h.1 hh.symm

theorem valid_cycle2 (a b : V) (h : Valid a b) : Valid (a ⊹ b) a := by
  have hh := valid_cycle b (a ⊹ b) (valid_cycle a b h)
  rw [cancel_left_pair] at hh
  exact hh


theorem scoreAt_six (B : Mark) (a b : V) :
    let T := snap a b B
    let kx := profile (fun c => (T c).r) (fun c => (T c).x)
    let ky := profile (fun c => (T c).r) (fun c => (T c).y)
    let kz := profile (fun c => (T c).r) (fun c => (T c).z)
    let xyz := ∑ c, (signedPart a b T c).1
    let xx := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).x * (T c).x else 0
    let yy := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).y * (T c).y else 0
    let zz := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).z * (T c).z else 0
    scoreAt a b (snap a b B) = combine kx ky (T 0).y (T 0).z xyz xx ∧
    scoreAt b a (snap b a B) = combine ky kx (T 0).x (T 0).z xyz yy ∧
    scoreAt b (a ⊹ b) (snap b (a ⊹ b) B) = combine kz kx (T 0).x (T 0).y xyz zz ∧
    scoreAt (a ⊹ b) a (snap (a ⊹ b) a B) = combine ky kz (T 0).z (T 0).x xyz yy ∧
    scoreAt (a ⊹ b) b (snap (a ⊹ b) b B) = combine kx kz (T 0).z (T 0).y xyz xx ∧
    scoreAt a (a ⊹ b) (snap a (a ⊹ b) B) = combine kz ky (T 0).y (T 0).x xyz zz :=
  ⟨scoreAt_id B a b,
   scoreAt_swap B a b,
   scoreAt_cycle B a b,
   scoreAt_cycle2 B a b,
   scoreAt_swap_cycle B a b,
   scoreAt_swap_cycle2 B a b⟩

theorem localMark_six (B : Mark) (a b : V) (h : Valid a b) :
    let T := snap a b B
    let kx := profile (fun c => (T c).r) (fun c => (T c).x)
    let ky := profile (fun c => (T c).r) (fun c => (T c).y)
    let kz := profile (fun c => (T c).r) (fun c => (T c).z)
    let xyz := ∑ c, (signedPart a b T c).1
    let xx := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).x * (T c).x else 0
    let yy := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).y * (T c).y else 0
    let zz := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).z * (T c).z else 0
    localMark a b B = combine kx ky (T 0).y (T 0).z xyz xx ∧
    localMark b a B = combine ky kx (T 0).x (T 0).z xyz yy ∧
    localMark b (a ⊹ b) B = combine kz kx (T 0).x (T 0).y xyz zz ∧
    localMark (a ⊹ b) a B = combine ky kz (T 0).z (T 0).x xyz yy ∧
    localMark (a ⊹ b) b B = combine kx kz (T 0).z (T 0).y xyz xx ∧
    localMark a (a ⊹ b) B = combine kz ky (T 0).y (T 0).x xyz zz := by
  have hs := valid_swap a b h
  have hc := valid_cycle a b h
  have hd := valid_cycle2 a b h
  have ht := valid_swap b (a ⊹ b) hc
  have hu := valid_swap (a ⊹ b) a hd
  simp only [localMark, h, hs, hc, hd, ht, hu, ↓reduceIte]
  exact scoreAt_six B a b

theorem localMark_sum_six (B : Mark) (a b : V) (h : Valid a b) :
    let T := snap a b B
    let kx := profile (fun c => (T c).r) (fun c => (T c).x)
    let ky := profile (fun c => (T c).r) (fun c => (T c).y)
    let kz := profile (fun c => (T c).r) (fun c => (T c).z)
    let xyz := ∑ c, (signedPart a b T c).1
    let xx := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).x * (T c).x else 0
    let yy := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).y * (T c).y else 0
    let zz := ∑ c, if outside a b c && (T c).r == -(T 0).r then (T c).z * (T c).z else 0
    localMark a b B +
      localMark b a B +
      localMark b (a ⊹ b) B +
      localMark (a ⊹ b) a B +
      localMark (a ⊹ b) b B +
      localMark a (a ⊹ b) B =
    combine kx ky (T 0).y (T 0).z xyz xx +
      combine ky kx (T 0).x (T 0).z xyz yy +
      combine kz kx (T 0).x (T 0).y xyz zz +
      combine ky kz (T 0).z (T 0).x xyz yy +
      combine kx kz (T 0).z (T 0).y xyz xx +
      combine kz ky (T 0).y (T 0).x xyz zz := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := localMark_six B a b h
  simp only [h₁, h₂, h₃, h₄, h₅, h₆]



end Six
