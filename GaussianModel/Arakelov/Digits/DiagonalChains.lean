import GaussianModel.Arakelov.Digits.JetCount

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {k : Type} [CommRing k] {d l t : ℕ} {X : Variety k} {a b g : X.G}

namespace Frame
variable (F : Frame X d)

def double (g b) (f : (X.prod X).A) (p : F.V g) (q : F.V b) : k := F.cov b q (F.coords g f p)

def Link (t : ℕ) (y : F.V g → F.V b → k) : Prop := ∃ f, (f ∈ (X.prod X).deg (g, b) ∧ f ∈ diagonal X ^ t) ∧ F.double g b f = y

def Chain : ∀ {l : ℕ} {g b : X.G}, (Fin (l + 1) → ℕ) → (F.V g → (Fin l → F.V a) → F.V b → k) → Prop
  | 0, _, _, T, y => ∀ z, F.Link (T 0) (y · z ·)
  | _ + 1, _, _, T, y => (∀ q, Chain (Fin.tail T) fun u z p => y u (Fin.cons p z) q) ∧ ∀ u z, F.Link (T 0) fun p q => y u (Fin.cons p z) q

def Ker (T : Fin (l + 1) → ℕ) (g b : X.G) (f : (Fin l → F.V a) → (X.prod X).A) : Prop := (∀ z, f z ∈ (X.prod X).deg (g, b)) ∧ F.Chain T fun p z q => F.double g b (f z) p q

variable {F}

theorem double_turn (f p q) : F.double b g (turn f) q p = F.double g b f p q := eval_turn ..

theorem Link.flip {y : F.V g → F.V b → k} : F.Link t y → F.Link t fun q p => y p q
  | ⟨f, m, e⟩ => ⟨turn f, ⟨turn_deg m.1, turn_mem.2 m.2⟩, e ▸ funext₂ fun _ _ => double_turn ..⟩

theorem link_iff {f} (m : f ∈ (X.prod X).deg (g, b)) : F.Link t (F.double g b f) ↔ f ∈ diagonal X ^ t := ⟨fun ⟨f', m', e⟩ => by
  rw [← F.gather_coords m, show F.coords g f = F.coords g f' from funext fun p => (F.sum (F.coords_deg m p)).symm.trans
    (.trans (sum_congr rfl fun q _ => congrArg (· • _) (congrFun₂ e p q).symm) (F.sum (F.coords_deg m'.1 p))), F.gather_coords m'.1]
  exact m'.2, fun h => ⟨f, ⟨m, h⟩, rfl⟩⟩

theorem chain_snoc {T} {y : F.V g → (Fin (l + 1) → F.V a) → F.V b → k} :
    F.Chain T y ↔ (∀ u, F.Chain (Fin.init T) fun p z q => y u (Fin.snoc z p) q) ∧ ∀ q z, F.Link (T (.last _)) fun u p => y u (Fin.snoc z p) q := by
  induction l generalizing b with
  | zero =>
    have (z : Fin 0 → F.V a) (p) : (Fin.snoc z p : Fin 1 → F.V a) = Fin.cons p z := funext (Fin.cases rfl (·.elim0))
    simp only [this]; exact and_comm
  | succ l ih =>
    rw [Chain]; simp only [ih (T := Fin.tail T)]
    simp only [Chain, forall_and, ← Fin.tail_init_eq_init_tail]
    refine and_right_comm.trans (and_congr (and_congr (by simp only [Fin.cons_snoc_eq_snoc_cons]; exact forall_comm) (forall_congr' fun u => ?_)) ?_)
    · exact ((Fin.snocEquiv _).surjective.forall.trans Prod.forall).trans (by simp only [← Fin.cons_snoc_eq_snoc_cons]; rfl)
    · simp only [Fin.forall_fin_succ_pi (n := l), Fin.cons_snoc_eq_snoc_cons]; rfl

theorem Chain.flip {T} {y : F.V g → (Fin l → F.V a) → F.V b → k} (h : F.Chain T y) : F.Chain (T ∘ Fin.rev) fun q z p => y p (z ∘ Fin.rev) q := by
  induction l generalizing b with
  | zero => exact fun _ => (h _).flip
  | succ l ih =>
    rw [chain_snoc]; simp only [Fin.snoc_comp_rev]
    exact ⟨fun q => by convert ih (h.1 q) using 1; ext; simp [Fin.init, Fin.tail, Fin.rev_castSucc], fun u z => by simpa using (h.2 u _).flip⟩

theorem Ker.flip {T} {f : (Fin l → F.V a) → _} (h : F.Ker T g b f) : F.Ker (T ∘ Fin.rev) b g fun z => turn (f (z ∘ Fin.rev)) :=
  ⟨fun _ => turn_deg (h.1 _), by simpa only [double_turn] using h.2.flip⟩

theorem Chain.exists {T} {y : F.V g → (Fin l → F.V a) → F.V b → k} (h : F.Chain T y) : ∃ f, F.Ker T g b f ∧ ∀ p z q, F.double g b (f z) p q = y p z q := by
  have norm {T g b} {y : F.V g → (Fin l → F.V a) → F.V b → k} (h : F.Chain T y) (u z) : ∃ f ∈ X.deg b, ∀ q, F.cov b q f = y u z q := by
    cases l
    · obtain ⟨f, m, e⟩ := h z; exact ⟨_, F.coords_deg m.1 u, congrFun₂ e u⟩
    · obtain ⟨f, m, e⟩ := h.2 u (Fin.tail z); exact ⟨_, F.coords_deg m.1 (z 0), fun q => by simpa using! congrFun₂ e (z 0) q⟩
  choose v m e using norm h; choose w m' e' using norm h.flip
  have eq (p z q) : F.double g b (F.gather (v · z)) p q = y p z q := by
    have e' (p) : F.cov g p (w q (z ∘ Fin.rev)) = y p z q := by simpa [Function.comp_def] using e' q (z ∘ Fin.rev) p
    exact (eval_turn ..).symm.trans (.trans (congrArg _ ((F.second_gather ..).trans (by simp only [e, ← e', F.sum (m' ..)]))) (e' p))
  exact ⟨_, ⟨fun z => F.gather_deg (m · z), by simpa only [eq]⟩, eq⟩

variable (F) in
theorem second_sum {f} (m : f ∈ (X.prod X).deg (g, b)) (φ) : second φ f = ∑ q, φ (F.vec b q) • second (F.cov b q) f := by
  conv_lhs => rw [← turn_turn (f := f), ← F.gather_coords (turn_deg m)]
  simp [second, gather_eq, coords, Algebra.smul_def]

end Frame

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

def rename {V W : Type} (φ : V ≃ W) (K : S.𝒜.Sub V) : S.𝒜.Sub W := fun α => (K α).comap (.funLeft _ _ φ)

def start (L V : Type) : Unit × V ≃ (Fin 0 → L) × V := .prodCongr (.ofUnique ..) (.refl _)

def step (l) (L V : Type) : ((Fin l → L) × V) × L ≃ (Fin (l + 1) → L) × V :=
  ⟨fun p => (Fin.cons p.2 p.1.1, p.1.2), fun p => ((Fin.tail p.1, p.2), p.1 0), fun _ => rfl, fun _ => by simp⟩

def tower (a g : X.G) : ∀ {l}, (Fin (l + 1) → ℕ) → S.𝒜.Sub ((Fin l → S.F.V a) × S.F.V g)
  | 0, T => S.rename (start ..) (S.full (T 0) g)
  | _ + 1, T => S.rename (step ..) (S.omega (T 0) a (tower a g (Fin.tail T)))

variable {S}

section
variable {V W : Type} {K : S.𝒜.Sub V}

theorem sec_rename {φ : V ≃ W} {v} : v ∈ sec (S.rename φ K) b ↔ v ∘ φ ∈ sec K b := by simp only [mem_sec, φ.surjective.forall]; rfl

theorem lin_rename {φ : V ≃ W} {y} : y ∈ S.lin b (S.rename φ K) ↔ (fun p => y (φ p.1, p.2)) ∈ S.lin b K :=
  ⟨fun ⟨_, m, e⟩ => ⟨_, sec_rename.1 m, e ▸ rfl⟩, fun ⟨v, m, e⟩ => ⟨v ∘ φ.symm, sec_rename.2 (by simpa [Function.comp_def] using m),
    funext fun p => by simpa using! congrFun e (φ.symm p.1, p.2)⟩⟩

theorem lin_omega [Fintype V] (P : Module.End k (V → X.A)) (mem : ∀ v, P v ∈ sec K a) (fix : ∀ v ∈ sec K a, P v = v) (p : S.Big t a) (q : S.Big t b) {y} :
    y ∈ S.lin b (S.omega t a K) ↔ (∀ q, (y ⟨·, q⟩) ∈ S.lin a K) ∧ ∀ z, S.F.Link t fun p q => y ((z, p), q) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨f, m, eq⟩ := (mem_sec_omega P mem fix p q).1 hv
    obtain rfl := funext eq
    exact ⟨fun q => ⟨_, (mem_both.1 m).2 (S.F.cov b q), funext fun _ => eval_turn ..⟩, fun z => ⟨_, (mem_both.1 m).1 z, rfl⟩⟩
  intro ⟨x, h⟩
  choose f m eq using h; choose v hv eq' using x
  refine ⟨_, (mem_sec_omega P mem fix p q).2 ⟨f, mem_both.2 ⟨m, fun φ => ?_⟩, fun _ => rfl⟩, funext fun z => congrFun₂ (eq z.1.1) z.1.2 z.2⟩
  convert sum_mem fun q (_ : q ∈ univ) => Submodule.smul_mem _ (φ (S.F.vec b q)) (hv q) using 1
  have this q : second (S.F.cov b q) ∘ f = v q := by
    rw [← S.F.form_coord a (mem_sec.1 (hv q)).1, eq', ← S.F.form_coord (v := second _ ∘ f) a fun z => second_deg (m z).1 _]
    exact congrArg _ (funext fun z => (eval_turn ..).trans (congrFun₂ (eq z.1) z.2 q))
  ext z; simpa [← this] using S.F.second_sum (m z).1 φ
end

section
variable {V W : ℕ+ → Type} {E : ∀ n, S.𝒜.Sub (V n)} (φ : ∀ n, V n ≃ W n)

theorem Positive.rename (h : S.Positive E a) : S.Positive (fun n => S.rename (φ n) (E n)) a := by
  refine ⟨⟨fun n α β g v m => h.1.1 n α β g (v ∘ φ n) fun _ => m _, fun α => (h.1.2 α).retract (fun n => .funLeft _ _ (φ n).symm) (fun n => .funLeft _ _ (φ n)) (.index _) (.index _)
    (fun n y m => by simpa [Setup.rename, LinearMap.funLeft, Function.comp_def]) fun n y m => ⟨m, by ext; simp⟩⟩, fun m p J n c hc z => ?_⟩
  obtain ⟨b, hb, e⟩ := h.2 m p n (fun i v => c i (φ _ v)) (fun T => ⟨.of fun _ _ => (hc T).1.seq .., fun i => sec_rename.1 ((hc T).2 i)⟩) fun _ _ => z ..
  exact ⟨fun i w => b i ((φ _).symm w), fun T => ⟨.of fun _ _ => (hb T).1.seq .., fun i => sec_rename.2 (by simpa [Function.comp_def] using (hb T).2 i)⟩, fun i w => by simpa using e i ((φ _).symm w)⟩
end

variable (S) in
structure Ample (t c : ℕ) : Prop where
  big : S.Big t (-(card S.σ • S.x.deg) + c • S.x.deg)
  top {g : X.G} : 0 ≤ e.degree (g - c • S.x.deg) → S.Positive (V := fun _ => Unit) (fun _ => ⊤) g
  omega : ∀ s ≤ t, ∀ {V : ℕ+ → Type} [∀ n, Fintype (V n)] [CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} {a : X.G}, S.Positive E a →
    0 ≤ e.degree a → S.Positive (fun n : ℕ+ => S.omega (s * n) ((n : ℕ) • (a + c • S.x.deg)) (E n)) (c • S.x.deg)

variable (S) in
abbrev leg (c : ℕ) := c • S.x.deg + c • S.x.deg

variable (S) in
def High (c : ℕ) (g : X.G) : Prop := 0 ≤ e.degree (g - S.leg c)

variable {c : ℕ} {T : Fin (l + 1) → ℕ}

theorem high_leg : S.High c (S.leg c) := by simp [High]

theorem High.add (h : S.High c g) (p : 0 ≤ e.degree b) : S.High c (g + b) := by rw [High, add_sub_right_comm, map_add]; exact add_nonneg h p

variable (S) in
abbrev towers (g : X.G) (c : ℕ) (T : Fin (l + 1) → ℕ) (n : ℕ+) := S.tower ((n : ℕ) • S.leg c) ((n : ℕ) • g) (T · * n)

namespace Ample
variable (h : S.Ample t c)
include h

theorem large (hg : S.High c g) {s} (le : s ≤ t) : S.Big s g := (h.big.add S (card S.σ + c)).mono le_rfl le (by convert hg using 0; rw [High, iff_iff_eq]; congr 3; module)

theorem full (hg : S.High c g) {s} (le : s ≤ t) : S.Positive (fun n : ℕ+ => S.full (s * n) ((n : ℕ) • g)) (c • S.x.deg) := by
  obtain ⟨g, rfl⟩ := add_right_surjective (c • S.x.deg) g
  rw [High, add_sub_add_right_eq_sub] at hg
  exact h.omega s le (h.top hg) (by simpa using add_nonneg hg (S.nonneg c))

variable (le : ∀ j, T j ≤ t) (hg : S.High c g)
include le hg

theorem positive : S.Positive (S.towers g c T) (c • S.x.deg) := by
  induction l with
  | zero => exact (h.full hg (le 0)).rename _
  | succ l ih => exact (h.omega _ (le 0) (ih (T := Fin.tail T) fun _ => le _) (S.nonneg c)).rename _

theorem lin (hb : S.Big t b) {n : ℕ+} {y} : y ∈ S.lin ((n : ℕ) • b) (S.towers g c T n) ↔ S.F.Chain (T · * n) fun u z q => y ((z, u), q) := by
  induction l generalizing b with
  | zero =>
    refine lin_rename.trans ((lin_omega (S.F.form _ ∘ₗ S.F.coord _) (fun _ => mem_sec.2 ⟨fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (S.F.vec_mem _ _), by simp⟩)
      (fun _ m => S.F.form_coord _ (mem_sec.1 m).1) ((h.large hg (le 0)).smul n) ((hb.mono le_rfl (le 0) (by simp)).smul n)).trans ((and_iff_right_of_imp fun k q => ?_).trans ?_))
    · choose f m e using k
      exact ⟨fun z => second (S.F.cov _ q) (f z), mem_sec.2 ⟨fun z => second_deg (m z).1 _, by simp⟩, funext fun z => (eval_turn ..).trans (congrFun₂ (e z.1) z.2 q)⟩
    · exact (Equiv.ofUnique ..).forall_congr fun _ => .rfl
  | succ l ih =>
    obtain ⟨P, -, mem, fix⟩ := ((h.positive (T := Fin.tail T) (fun _ => le _) hg).framed c).proj
    exact lin_rename.trans ((lin_omega _ (mem n) (fix n) ((h.large high_leg (le 0)).smul n) ((hb.mono le_rfl (le 0) (by simp)).smul n)).trans
      (and_congr (forall_congr' fun _ => ih (T := Fin.tail T) (fun _ => le _) (h.large high_leg le_rfl)) (Prod.forall.trans forall_comm)))

theorem sec (hb : S.Big t b) {n : ℕ+} {v} : v ∈ Digit.sec (S.towers g c T n) ((n : ℕ) • b) ↔
    ∃ f, S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f ∧ (fun z => S.F.coords _ (f z.1) z.2) = v := by
  constructor
  · intro m
    obtain ⟨f, ker, eq⟩ := ((h.lin le hg hb).1 ⟨v, m, rfl⟩).exists
    exact ⟨f, ker, (S.F.form_coord _ fun _ => S.F.coords_deg (ker.1 _) _).symm.trans (.trans (congrArg _ (funext fun _ => eq ..)) (S.F.form_coord _ (mem_sec.1 m).1))⟩
  · rintro ⟨f, ker, rfl⟩
    obtain ⟨v, m, eq⟩ := (h.lin le hg hb (y := S.F.coord _ fun z => S.F.coords _ (f z.1) z.2)).2 ker.2
    rwa [← S.F.form_coord _ fun z : _ × _ => S.F.coords_deg (ker.1 z.1) z.2, ← eq, S.F.form_coord _ (mem_sec.1 m).1]

end Ample

theorem size_leg (S : Setup d X) (g) : ∃ C, ∀ n : ℕ+, card (S.F.V ((n : ℕ) • g)) ≤ C * n ^ d :=
  have ⟨C, le⟩ := S.F.card_le (ShortDeg.smul (u := PNat.val) .refl g)
  ⟨C * 2 ^ d, fun n => (le n).trans (by rw [mul_assoc, ← mul_pow]; gcongr; linarith [n.pos])⟩

theorem size_legs (S : Setup d X) (g l) : ∃ C, ∀ n : ℕ+, card (Fin l → S.F.V ((n : ℕ) • g)) ≤ C * n ^ (l * d) :=
  have ⟨C, le⟩ := S.size_leg g; ⟨C ^ l, fun n => by simpa [pow_mul', mul_pow] using Nat.pow_le_pow_left (le n) l⟩

end Setup
end Arakelov.Digit
