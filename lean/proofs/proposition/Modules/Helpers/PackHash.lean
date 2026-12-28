import Helpers.PackOps
open Finset
namespace Six

/- The choice of chart is arbitrary in the averaging proof. It assigns one byte to
   each residue. The companion generator checks agreement with the old 195 labels
   where the previous certificate was evaluated. -/
def shortChart : Nat := 3258209044819027362768266196726922030671781556628168513289624870532483468173613336163090464870229457945999811463504495873020959808540191132141547400157889631140122052418725429742327435189115815308417698525489900090227185395431796938153253861966182489737002245589080206711648324221127712452695217553455747366648390508213097611915305952201955665961334095552859141777638166288132765241988123202195019894318183292843179721681542214603898179230063868599361945557780482861692478413143382593445200318342470544318764906504231188747117863485855787268657029981054718093318158530597515171213931613157360330483147191012835020333921013314517315020774413189170655320593321648267199758367383373637821165608129664727932439285395684740420609705219094837715770480647442798972809662358157343434635761925260107902066203444250754080898043079621769575779898174095936603822344681454773159103268735419145727807458458491926380254381138581514202845045812089599039575843566246477857994098758618228678584633300069582307284844509425605594513767329850726314202477530897503891214682008962576544235234781642250060896813167625889107729709100916456985714216401220947984657538515398865577295582588631532109449841904013486353469751087272888584387752201848779176151153909045886821483466846149791634671872715259934114736208976785982062086214150033935720156081775041925527298718530105052566117887342210176449246040430064554476068335786973111945184531600151322639537725845321501981917562922053010249027490924751728616434517729283230481131179839402562769716987205609570938363780900248931721689980466617402316960136618214794684844785444390652401951887561928206916656545224295589112781915266613066716790587311612632900648980460897859105043641202508811638748323500658136682443293811868891924607147135397477035865801391861840923698785902836144771694976602640175046323791203575349448182457568050782173573738374300064775035178929763632292954308669243524214786581739930681011678795741770427161872172410809431779324108214339952563534477734573567964453578782058415008243657987305782149532315456137433025107747931276237072189963036911858593333994392897248963590268818305710632676149651802464966562309469650401775485894476534367502591466589225736896896801187877133751518305801308271973659603229779270980592837787313343213878601491801972422086105083836309808714478393989385843121783047919180568090239326338011108682451768945041721421091604705718287025399726630219541275541675565041347617063198651119862548291773449155
def chartAt (n : Nat) : Nat := ((shortChart >>> (8*n)) % 256) % 196
def locate2 (v : Int) : Key :=
  ⟨chartAt (v % 1023).toNat, Nat.mod_lt _ (by decide)⟩

def gate (r x : Int) (h s : Nat) : Nat :=
  if 192 - (h : Int) ≤ r ∧ x.natAbs ≤ s then 1 else 0

def momentsN (r x : Int) : Nat :=
  gate r x 193 1 + 6 * gate r x 191 1 + 4 * gate r x 195 2

def momentCode2 (r x : Int) : Int := momentsN r x

def profile2 (R X : V → Int) : Key :=
  locate2 (919 * X 0 + 476 * R 0 + ∑ c, momentCode2 (R c) (X c))

lemma momentCode2_abs (r x y : Int) (h : x.natAbs = y.natAbs) :
    momentCode2 r x = momentCode2 r y := by
  simp only [momentCode2, momentsN, gate, h]

def gateP (r x h s : Nat) : Nat :=
  ((r + h * laneOnes) &&&
    ((x + (192+s) * laneOnes) ^^^ (x + (191-s) * laneOnes)) &&&
    (256 * laneOnes)) / 256

def momentsP (r x : Nat) : Nat :=
  gateP r x 193 1 + 6 * gateP r x 191 1 + 4 * gateP r x 195 2

def packedKey (r x : Nat) : Nat :=
  chartAt ((919 * (x % 1024) + 476 * (r % 1024) + 744 + momentsP r x) % 1023)

lemma mask8 (n : Nat) : n &&& 256 = if n.testBit 8 then 256 else 0 := by
  change n &&& 2^8 = if n.testBit 8 then 2^8 else 0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  split
  · rename_i e
    rw [Nat.testBit_two_pow]
    by_cases h : 8 = j
    · subst j; rw [e]; decide
    · simp [h]
  · rename_i e
    by_cases h : 8 = j
    · subst j; simp [e]
    · simp [h]

lemma test8 (n : Nat) (hn : n < 512) : n.testBit 8 = decide (256 ≤ n) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  change n / 256 % 2 = 1 ↔ 256 ≤ n
  omega

lemma gate_single (r x : Int) (h s : Nat) (hr : -64 ≤ r ∧ r ≤ 64)
    (hx : -64 ≤ x ∧ x ≤ 64) (hh : h ≤ 255) (hs : s ≤ 8) :
    (((r+64).toNat + h) &&&
     (((x+64).toNat + (192+s)) ^^^ ((x+64).toNat + (191-s))) &&& 256) =
     256 * gate r x h s := by
  rw [mask8, Nat.testBit_and, Nat.testBit_xor, test8 _ (by omega),
      test8 _ (by omega), test8 _ (by omega)]
  have eqv :
      (decide (256 ≤ (r+64).toNat + h) &&
       (decide (256 ≤ (x+64).toNat + (192+s)) ^^ decide (256 ≤ (x+64).toNat + (191-s)))) =
      decide (192 - (h : Int) ≤ r ∧ x.natAbs ≤ s) := by
    apply Bool.eq_iff_iff.mpr
    have bx (u v : Bool) : ((u ^^ v) = true) ↔ ((u = true ∧ v = false) ∨ (u = false ∧ v = true)) := by
      cases u <;> cases v <;> decide
    simp only [Bool.and_eq_true, bx, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [eqv]
  simp only [decide_eq_true_eq, gate]
  split <;> simp

lemma gateP_eq (R X : V → Int) (hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64)
    (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64) (h s : Nat) (hh : h ≤ 255) (hs : s ≤ 8) :
    gateP (packI R) (packI X) h s = pack (fun i => gate (R i) (X i) h s) := by
  have b₁ (i : V) : (R i + 64).toNat + h < 1024 := by have := hr i; omega
  have b₂ (i : V) : (X i + 64).toNat + (192+s) < 1024 := by have := hx i; omega
  have b₃ (i : V) : (X i + 64).toNat + (191-s) < 1024 := by have := hx i; omega
  have b₄ (i : V) : ((X i + 64).toNat + (192+s)) ^^^ ((X i + 64).toNat + (191-s)) < 1024 :=
    Nat.xor_lt_two_pow (n:=10) (b₂ i) (b₃ i)
  have b₅ (i : V) :
      ((R i + 64).toNat + h) &&&
      (((X i + 64).toNat + (192+s)) ^^^ ((X i + 64).toNat + (191-s))) < 1024 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (b₁ i)
  simp only [gateP,packI,lanes_eq,pack_add]
  rw [pack_xor _ _ b₂ b₃,pack_and _ _ b₁ b₄,pack_and _ _ b₅ (fun _ => by decide)]
  simp only [fun i => gate_single (R i) (X i) h s (hr i) (hx i) hh hs]
  rw [← pack_mul, Nat.mul_div_cancel_left _ (by decide)]

lemma momentsP_eq (R X : V → Int) (hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64)
    (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64) :
    momentsP (packI R) (packI X) = pack (fun i => momentsN (R i) (X i)) := by
  rw [momentsP, gateP_eq R X hr hx 193 1 (by decide) (by decide),
    gateP_eq R X hr hx 191 1 (by decide) (by decide),
    gateP_eq R X hr hx 195 2 (by decide) (by decide), pack_mul, pack_mul, pack_add, pack_add]
  rfl

lemma packI_mod (R : V → Int) (hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64) :
    packI R % 1024 = (R 0 + 64).toNat := by
  apply pack_zero_digit
  intro i
  have := hr i
  omega

lemma compact_residue (r x : Int) (a b : Nat) (hr : -64 ≤ r) (hx : -64 ≤ x)
    (hab : a % 1023 = b % 1023) :
    (919 * (x + 64).toNat + 476 * (r + 64).toNat + 744 + a) % 1023 =
    ((919 * x + 476 * r + b) % 1023 : Int).toNat := by
  omega

theorem packedKey_eq (R X : V → Int) (hr : ∀ i, -64 ≤ R i ∧ R i ≤ 64)
    (hx : ∀ i, -64 ≤ X i ∧ X i ≤ 64) :
    packedKey (packI R) (packI X) = (profile2 R X).val := by
  rw [packedKey, momentsP_eq R X hr hx, packI_mod R hr, packI_mod X hx]
  unfold profile2 locate2 momentCode2
  simp only [← Nat.cast_sum]
  exact congrArg chartAt
    (compact_residue _ _ _ _ (hr 0).1 (hx 0).1 (pack_mod (fun i => momentsN (R i) (X i))))

end Six
