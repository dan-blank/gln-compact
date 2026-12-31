import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Functoriality.SmallRank.Statements.TensorProductLifting.CongruenceSubgroupCharacter
import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.HighestWeightFunctions
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup

def ExistsHighestWeightRep : Prop := ∀ (n : ℕ) (a : Fin n → ℤ), Antitone a → ∃ d ξ, IsHighestWeightRep (d := d) a ξ

def PadicEmbeddingsAndAuxiliaryPrimes : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  (∀ (l : ℕ) [Fact l.Prime], ∃ (pl : (E →+* Ql l) → Pl E) (ext : ∀ τ, Ew E (pl τ) →+* Ql l),
    (∀ τ, Continuous (ext τ)) ∧ (∀ τ x, ext τ (algebraMap E _ x) = τ x) ∧
    (∀ τ x, Valued.v x ≤ 1 ↔ ‖ext τ x‖ ≤ 1) ∧ ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal ↔ ∃ τ, pl τ = w) ∧
  (∀ (l : ℕ) [Fact l.Prime], HasSplitImaginaryQuadratic E l → ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal → conjPlace E w ≠ w) ∧
  ∀ (d : ℕ) (δ : E) (N : ℕ), 0 < d → δ ^ 2 = -(d : E) → ∃ (l : ℕ) (_ : Fact l.Prime), N < l ∧ HasSplitImaginaryQuadratic E l

def IsFirstHeckeDiagonal {k : Type} [Field k] {n : ℕ} (ϖ : k) (g : GL (Fin n) k) : Prop :=
  g.val = Matrix.diagonal fun i => if i.val = 0 then ϖ else 1
def IsReps {H : Type} [Group H] (K : Subgroup H) (g : H) (J : Finset H) : Prop :=
  (∀ j ∈ J, ∃ u ∈ K, ∃ v ∈ K, j = u * g * v) ∧ ∀ u ∈ K, ∀ v ∈ K, ∃! j, j ∈ J ∧ j⁻¹ * (u * g * v) ∈ K

def FirstHeckeOperatorFrobeniusTrace : Prop := ∀ (x : Pt) (n : ℕ) (σ : Rp (AutomorphicComparison.GLv (Fin n) x.v)) (ϖ : x.K) g J, 0 < n → σ.Good →
  σ.Sph → x.Unif ϖ → IsFirstHeckeDiagonal ϖ g → IsReps (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) g J →
  ∀ y : σ.Y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), σ.π k y = y) →
    ∑ j ∈ J, σ.π j y = (SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.rec' x _ (σ.tw ((1 - (n : ℂ)) / 2)))).sum • y

def Spread {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  ∃ (p : Ew E w) (ψ : AddChar (Ew E w) ℂ) (β : Fin n → Ew E w), TensorProductLifting.W.Setup p ψ β ∧
    ∃ y ≠ 0, ∀ g, TensorProductLifting.W.Near ‖p‖ g → σ.π g y = TensorProductLifting.W.chi ψ β g • y
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
attribute [instance] LocDiv.fld LocDiv.fin
noncomputable def tameCharacterExtendedByZero {w : Pl E} (L : LocDiv n B w) (ϖ : (Ew E w)ˣ) {R : Type} [CommRing R] (η : L.κ →* R)
    (x : LocalAlgebraAt B w) : R :=
  if h : ∃ p : ℤ × L.O, L.red p.2 ≠ 0 ∧ x = ((ϖ ^ p.1 : (Ew E w)ˣ) : Ew E w) • (p.2 : LocalAlgebraAt B w)
    then η (L.red h.choose.2) else 0
def HeckeOperatorIndex₃ {C : AdConj E} {S : Finset (Pl E)} (F : Frame n B C S) : Type :=
  {p : Σ w : Pl E, Spl B n w × Ew E w // p.1 ∉ S ∧ conjPlace E p.1 ≠ p.1 ∧
    (F.O p.1 : Set (LocalAlgebraAt B p.1)) = ordOf B p.2.1 ∧ Valued.v p.2.2 = WithZero.exp (-1 : ℤ)}
structure Hk {C : AdConj E} {S : Finset (Pl E)} (F : Frame n B C S) where
  g : HeckeOperatorIndex₃ F → FiniteAdelicUnitaryGroup₄ B C
  J : HeckeOperatorIndex₃ F → Finset (FiniteAdelicUnitaryGroup₄ B C)
  mem : ∀ i, g i ∈ LocalUnitarySubgroup₂ B C i.1.1
  eq : ∀ i, IsFirstHeckeDiagonal i.1.2.2 (splitPlaceProjection C i.1.2.1 (g i))
  reps : ∀ i, IsReps (F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1) (g i) (J i)
  repsL : ∀ i, IsReps (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n)) (splitPlaceProjection C i.1.2.1 (g i)) ((J i).image (splitPlaceProjection C i.1.2.1))
  inj : ∀ i : HeckeOperatorIndex₃ F, Set.InjOn (splitPlaceProjection C i.1.2.1) (LocalUnitarySubgroup₂ B C i.1.1)
  KL : ∀ i : HeckeOperatorIndex₃ F, ∀ x ∈ LocalUnitarySubgroup₂ B C i.1.1, x ∈ F.K ↔ splitPlaceProjection C i.1.2.1 x ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n)
  inv : ∀ i, ∃ i', i'.1.1 = conjPlace E i.1.1 ∧ g i' = (g i)⁻¹
end

section
variable (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
def IsInducedByConjugation (C : AdConj E) (w : Pl E) (e : Ew E w ≃+* Ew E (conjPlace E w)) : Prop :=
  (∀ x, Valued.v (e x) = Valued.v x) ∧ ∀ x : Ad E, C.c x (conjPlace E w) = e (x w)
def TSplAt : Prop := ∀ (C : AdConj E) (w : Pl E), ∃ e, IsInducedByConjugation E C w e ∧ ∀ ψ : Spl B n w,
  ∃ ψ' : Spl B n (conjPlace E w), ∀ x, ψ' (pr B _ (dag B (adc C) x)) = ((ψ (pr B w x)).map e)ᵀ
def HeckeDataAndReducedNormAt : Prop := ∀ (C : AdConj E) (S : Finset (Pl E)) (F : Frame n B C S), 2 ≤ n → Datum B n C S →
  ReducedNormProperties n E B → FrameFacts F → TSplAt n E B → (∀ w ∈ S, Nonempty (LocDiv n B w)) →
  (∀ w, conjPlace E w = w → HypFacts n B C w) → Nonempty (Hk F) ∧
  (∀ y : Ad E, y * C.c y = 1 → (∃ g : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y) ∧
    ((∀ w, Valued.v (y w) = 1) → ∃ g ∈ F.K, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y)) ∧
  ∀ w ∉ S, conjPlace E w ≠ w → ¬ IsCompact {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1}
end
def SplitPlaceProperties : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B],
  TSplAt n E B
def THk : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B],
  HeckeDataAndReducedNormAt n E B
def IsStar {E : Type} [Field E] [NumberField E] {w u : Pl E} {n : ℕ} (e : Ew E w ≃+* Ew E u)
    (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) (σ' : Rp (AutomorphicComparison.GLv (Fin n) u)) : Prop :=
  ∃ f : σ.Y ≃ₗ[ℂ] σ'.Y, ∀ g y,
    f (σ.π g y) = σ'.π (SymplecticTransfer.starGL (Matrix.GeneralLinearGroup.map e.toRingHom g)) (f y)
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup

structure Cyc (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E))
    (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] (σ : L ≃ₐ[E] L) (cL : L ≃+* L) (a : E) :
    Prop where
  gal : IsGalois E L
  dim : Module.finrank E L = n
  gen : ∀ τ : L ≃ₐ[E] L, τ ∈ Subgroup.zpowers σ
  conj : ∀ (φ : L →+* ℂ) x, φ (cL x) = star (φ x)
  norm1 : a * star a = 1
  out : ∀ w ∉ S, ∃ y : Ew E w ⊗[E] L, Algebra.norm (Ew E w) y = algebraMap E _ a
  fld : ∀ w ∈ S, IsField (Ew E w ⊗[E] L)
  inn : ∀ w ∈ S, ∀ y : Ew E w ⊗[E] L, Algebra.norm (Ew E w) y ≠ algebraMap E _ a

end DefiniteUnitaryGroup
end
section

open scoped NumberField Classical
open IsDedekindDomain NumberField Matrix SymplecticTransfer

namespace DefiniteUnitaryGroup

def IsIndexedDoubleCosetReps {H ι : Type} [Group H] (K : Subgroup H) (g : H) (I : Finset ι) (b : ι → H) : Prop :=
  (∀ i ∈ I, ∃ u ∈ K, (b i)⁻¹ * (u * g) ∈ K) ∧ ∀ u ∈ K, ∃! i, i ∈ I ∧ (b i)⁻¹ * (u * g) ∈ K

section
variable {H ι ι' V : Type} [Group H] {K : Subgroup H} {g : H} [AddCommMonoid V]
theorem IsIndexedDoubleCosetReps.sum_indexedDoubleCosetReps_eq_sum_image {I : Finset ι} {b : ι → H} (h : IsIndexedDoubleCosetReps K g I b) (f : H → V)
    (hf : ∀ x, ∀ k ∈ K, f (x * k) = f x) :
    ∑ i ∈ I, f (b i) = ∑ c ∈ I.image fun i => (b i : H ⧸ K), f c.out := by
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (b i)
    rw [e, hf _ _ k.2]
  · intro i hi j hj e
    obtain ⟨u, hu, h1⟩ := h.1 i hi
    refine (h.2 u hu).unique ⟨hi, h1⟩ ⟨hj, ?_⟩
    exact QuotientGroup.eq.1 (Eq.trans (Eq.symm e) (QuotientGroup.eq.2 h1))
theorem IsIndexedDoubleCosetReps.sub {I : Finset ι} {b : ι → H} (h : IsIndexedDoubleCosetReps K g I b) {I' : Finset ι'} {b' : ι' → H}
    (h' : IsIndexedDoubleCosetReps K g I' b') : (I.image fun i => (b i : H ⧸ K)) ⊆ I'.image fun i => (b' i : H ⧸ K) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨u, hu, h1⟩ := h.1 i hi
  obtain ⟨j, ⟨hj, h2⟩, -⟩ := h'.2 u hu
  exact Finset.mem_image.2 ⟨j, hj, (QuotientGroup.eq.2 h2).trans (QuotientGroup.eq.2 h1).symm⟩
theorem IsIndexedDoubleCosetReps.sum {I : Finset ι} {b : ι → H} (h : IsIndexedDoubleCosetReps K g I b) {I' : Finset ι'} {b' : ι' → H}
    (h' : IsIndexedDoubleCosetReps K g I' b') (f : H → V) (hf : ∀ x, ∀ k ∈ K, f (x * k) = f x) :
    ∑ i ∈ I, f (b i) = ∑ i ∈ I', f (b' i) := by
  rw [h.sum_indexedDoubleCosetReps_eq_sum_image f hf, h'.sum_indexedDoubleCosetReps_eq_sum_image f hf, (h.sub h').antisymm (h'.sub h)]
theorem IsReps.isIndexedDoubleCosetReps_mul_left {J : Finset H} (h : IsReps K g J) {k : H} (hk : k ∈ K) :
    IsIndexedDoubleCosetReps K g J fun j => k * j := by
  refine ⟨fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := h.1 j hj
    refine ⟨k * u, mul_mem hk hu, ?_⟩
    convert inv_mem hv using 1; group
  · have := h.2 (k⁻¹ * u) (mul_mem (inv_mem hk) hu) 1 (one_mem _)
    simpa only [mul_one, _root_.mul_inv_rev, mul_assoc] using this
end

variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem sat_res (v : AdelicSymplecticBasics.Pl F) : ∃ R : Finset (AdelicSymplecticBasics.Fv F v), (R.card : ℝ) = qv v ∧ (∀ a ∈ R, ‖a‖ ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 1 → ∃ a ∈ R, ‖a - x‖ ≤ (qv v)⁻¹) ∧ ∀ a ∈ R, ∀ b ∈ R, ‖a - b‖ ≤ (qv v)⁻¹ → a = b := by
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
  choose s hs using IsLocalRing.residue_surjective (R := v.adicCompletionIntegers F)
  have key : ∀ a b : v.adicCompletionIntegers F, ‖(a : AdelicSymplecticBasics.Fv F v) - b‖ ≤ (qv v)⁻¹ ↔
      IsLocalRing.residue _ a = IsLocalRing.residue _ b := fun a b => by
    rw [← norm_lt_one_iff, Valued.toNormedField.norm_lt_one_iff, ← sub_eq_zero, ← map_sub, AutomorphyLiftingStatement.nonunit_iff]
    rfl
  refine ⟨Finset.univ.image fun c => (s c : AdelicSymplecticBasics.Fv F v), ?_, ?_, fun x hx => ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b e => by rw [← hs a, ← hs b, Subtype.ext e]),
      Finset.card_univ, ← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res]; rfl
  · simp only [Finset.mem_image]
    rintro _ ⟨c, -, rfl⟩; exact (mem_int_iff _).1 (s c).2
  · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (key _ ⟨x, (mem_int_iff _).2 hx⟩).2 (hs _)⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨c, -, rfl⟩ _ ⟨d, -, rfl⟩ h
    rw [key, hs, hs] at h; rw [h]

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} {F : Frame n B C S}

variable (B C) in
noncomputable def TrivialComponentsSubgroup (T : Set (Pl E)) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := ⨅ u ∈ T, (prG C u).ker
omit [FiniteDimensional E B] in
theorem mem_trivialComponentsSubgroup_iff {T : Set (Pl E)} {g : FiniteAdelicUnitaryGroup₄ B C} : g ∈ TrivialComponentsSubgroup B C T ↔ ∀ u ∈ T, prG C u g = 1 := by
  simp [TrivialComponentsSubgroup, Subgroup.mem_iInf]
omit [FiniteDimensional E B] in
theorem mem_Gv' {w : Pl E} {g : FiniteAdelicUnitaryGroup₄ B C} : g ∈ LocalUnitarySubgroup₂ B C w ↔ ∀ u, u ≠ w → u ≠ conjPlace E w → prG C u g = 1 := by
  simp [LocalUnitarySubgroup₂, Subgroup.mem_iInf]
omit [FiniteDimensional E B] in
theorem localUnitarySubgroup_conjPlace (w : Pl E) : LocalUnitarySubgroup₂ B C (conjPlace E w) = LocalUnitarySubgroup₂ B C w := by
  ext g; simp only [mem_Gv', cPl_cPl]; exact ⟨fun h u a b => h u b a, fun h u a b => h u b a⟩

theorem FrameFacts.ext_unitaryComponent (H : FrameFacts F) {a b : FiniteAdelicUnitaryGroup₄ B C} (h : ∀ w, prG C w a = prG C w b) : a = b :=
  Subtype.ext (Units.ext (H.ext _ _ fun w => congrArg Units.val (h w)))

theorem FrameFacts.comm (H : FrameFacts F) {a b : FiniteAdelicUnitaryGroup₄ B C}
    (h : ∀ w, prG C w a = 1 ∨ prG C w b = 1) : a * b = b * a :=
  H.ext_unitaryComponent fun w => by rcases h w with e | e <;> simp [e]

theorem FrameFacts.cm (H : FrameFacts F) (w : Pl E) : ∀ a ∈ LocalUnitarySubgroup₂ B C w, ∀ a' ∈ TrivialComponentsSubgroup B C {w, conjPlace E w},
    a * a' = a' * a := fun a ha a' ha' => H.comm fun u => by
  by_cases h : u ∈ ({w, conjPlace E w} : Set (Pl E))
  · exact .inr (mem_trivialComponentsSubgroup_iff.1 ha' u h)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact .inl (mem_Gv'.1 ha u h.1 h.2)

theorem FrameFacts.dec' (H : FrameFacts F) (w : Pl E) (g : FiniteAdelicUnitaryGroup₄ B C) : ∃ a ∈ LocalUnitarySubgroup₂ B C w,
    g * a⁻¹ ∈ TrivialComponentsSubgroup B C {w, conjPlace E w} ∧ (g ∈ F.K → a ∈ F.K) ∧ ∀ u, prG C u g = 1 → prG C u a = 1 := by
  obtain ⟨a, h1, h2⟩ := H.dec {w, conjPlace E w} (by rintro u (rfl | rfl) <;> simp [cPl_cPl]) g
  refine ⟨a, mem_Gv'.2 fun u a b => h2 u (by simp [a, b]), mem_trivialComponentsSubgroup_iff.2 fun u hu => by simp [h1 u hu],
    fun hg => (H.mem_K _).2 fun u => ?_, fun u hu => ?_⟩
  · by_cases h : u ∈ ({w, conjPlace E w} : Set (Pl E))
    · rw [h1 u h]; exact (H.mem_K _).1 hg u
    · rw [h2 u h]; exact one_mem _
  · by_cases h : u ∈ ({w, conjPlace E w} : Set (Pl E))
    · rw [h1 u h, hu]
    · exact h2 u h

theorem FrameFacts.exists_trivialComponents_mul_localUnitary (H : FrameFacts F) (w : Pl E) (g : FiniteAdelicUnitaryGroup₄ B C) : ∃ a ∈ LocalUnitarySubgroup₂ B C w,
    ∃ a' ∈ TrivialComponentsSubgroup B C {w, conjPlace E w}, g = a' * a :=
  let ⟨a, h, h', _⟩ := H.dec' w g; ⟨a, h, _, h', by simp⟩

theorem FrameFacts.closed_ker (H : FrameFacts F) (u : Pl E) :
    IsClosed ((prG (B := B) C u).ker : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  have : T2Space (LocalAlgebraAt B u) := by
    let e := (Module.finBasis (Ew E u) (LocalAlgebraAt B u)).equivFun
    have : IsModuleTopology (Ew E u) (LocalAlgebraAt B u) := ⟨rfl⟩
    exact T2Space.of_injective_continuous e.injective
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  exact isClosed_singleton.preimage (H.projectionContinuous₂ u)

theorem FrameFacts.cptA (H : FrameFacts F) (T : Set (Pl E)) :
    IsCompact ((F.K ⊓ TrivialComponentsSubgroup B C T : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  refine H.K_cpt.inter_right ?_
  change IsClosed (TrivialComponentsSubgroup B C T : Set (FiniteAdelicUnitaryGroup₄ B C))
  simp only [TrivialComponentsSubgroup, Subgroup.coe_iInf]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => H.closed_ker u
theorem FrameFacts.cptV (H : FrameFacts F) (w : Pl E) :
    IsCompact ((F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C)) := H.cptA _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ}
  {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)}

theorem mem_iso1 {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Γ V}
    {J : Subgroup Γ} {v : V} : v ∈ Iso' ρ J 1 ↔ ∀ k ∈ J, ρ k v = v := by
  simp [Iso']

theorem isOpen_setOf_one_hom_eq_one {J : Type} [Group J] [TopologicalSpace J] : IsOpen {k : J | (1 : J →* ℂˣ) k = 1} := by
  simp

theorem FrameFacts.glob (H : FrameFacts F) (hπ : Const (RationalPoints B C) τ π) (T₀ : Set (Pl E))
    (h : ∀ w ∉ T₀, HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) :
    HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  have := H.top
  have sm : ∀ f ∈ π, IsOpen {g | act τ g f = f} := fun f hf => isOpen_stabilizer_of_mem_SF (hπ.1 hf)
  have key : ∀ T : Finset (Pl E), HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C (T₀ ∪ T) : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) →
      HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert w T _ ih =>
      rintro ⟨x, hx, x0, hf⟩
      refine ih ?_
      by_cases hw : w ∈ T₀
      · refine ⟨x, hx, x0, fun u hu => hf u ⟨hu.1, mem_trivialComponentsSubgroup_iff.2 ?_⟩⟩
        rintro v (hv | hv)
        · exact mem_trivialComponentsSubgroup_iff.1 hu.2 v (.inl hv)
        · rcases Finset.mem_insert.1 hv with rfl | hv
          · exact mem_trivialComponentsSubgroup_iff.1 hu.2 _ (.inl hw)
          · exact mem_trivialComponentsSubgroup_iff.1 hu.2 _ (.inr hv)
      · obtain ⟨y, hy, y0, hy'⟩ := h w hw
        obtain ⟨z, hz, h1, h2, z0⟩ := combine hπ.irr sm _ _ (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) _ inf_le_right
          (H.cptV w) 1 isOpen_setOf_one_hom_eq_one
          (Iso' (act τ) (F.K ⊓ TrivialComponentsSubgroup B C (T₀ ∪ T) ⊓ TrivialComponentsSubgroup B C {w, conjPlace E w}) 1)
          (fun a ha x hx => mem_iso1.2 fun k hk => by
            rw [← Module.End.mul_apply, ← map_mul, ← H.cm w a ha k hk.2, map_mul, Module.End.mul_apply,
              mem_iso1.1 hx k hk]) hx
          (mem_iso1.2 fun k hk => hf k ⟨hk.1.1, mem_trivialComponentsSubgroup_iff.2 (by
            rintro v (hv | hv)
            · exact mem_trivialComponentsSubgroup_iff.1 hk.1.2 v (.inl hv)
            · rcases Finset.mem_insert.1 hv with rfl | hv
              · exact mem_trivialComponentsSubgroup_iff.1 hk.2 _ (by simp)
              · exact mem_trivialComponentsSubgroup_iff.1 hk.1.2 _ (.inr hv))⟩) x0 hy (mem_iso1.2 hy') y0
        refine ⟨z, hz, z0, fun g hg => ?_⟩
        obtain ⟨a, ha, b1, b2, b3⟩ := H.dec' w g
        have : g = g * a⁻¹ * a := by simp
        rw [this, map_mul, Module.End.mul_apply, mem_iso1.1 h2 a ⟨b2 hg.1, ha⟩]
        refine mem_iso1.1 h1 _ ⟨⟨F.K.mul_mem hg.1 (F.K.inv_mem (b2 hg.1)), mem_trivialComponentsSubgroup_iff.2 fun u hu => ?_⟩, b1⟩
        have := mem_trivialComponentsSubgroup_iff.1 hg.2 u hu
        simp [this, b3 u this]
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 hπ.2.1
  obtain ⟨T, hT⟩ := H.nhd
    { carrier := {g | act τ g x = x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp } (sm x hx)
  exact key T ⟨x, hx, x0, fun g hg => hT g hg.1 fun w hw => mem_trivialComponentsSubgroup_iff.1 hg.2 w (.inr hw)⟩

theorem FrameFacts.continuous_splitMatrixComponent (H : FrameFacts F) {w : Pl E} (ψ : Spl B n w) : Continuous (splitPlaceProjection C ψ) := by
  have : IsModuleTopology (Ew E w) (LocalAlgebraAt B w) := ⟨rfl⟩
  exact (Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.toLinearMap)).comp (H.projectionContinuous₂ w)

theorem FrameFacts.tr (H : FrameFacts F) (hπ : Const (RationalPoints B C) τ π) {w : Pl E} {ψ : Spl B n w} {σ}
    (hσ : Comp τ π ψ σ) (J : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hJ : J ≤ LocalUnitarySubgroup₂ B C w) (hc : IsCompact (J : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1}) {v} (hv : v ∈ π) (hvJ : v ∈ Iso' (act τ) J η) :
    ∃ φ : σ.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ), (∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, φ (σ.π (splitPlaceProjection C ψ g) y) = act τ g (φ y)) ∧
      v ∈ Submodule.span ℂ {u | ∃ a' ∈ TrivialComponentsSubgroup B C {w, conjPlace E w}, ∃ y,
        (∀ k : J, σ.π (splitPlaceProjection C ψ k) y = (η k : ℂ) • y) ∧ u = act τ a' (φ y)} := by
  have := H.top
  obtain ⟨g, φ, φ0, h1, h2⟩ := hσ
  exact ⟨φ, h2, transfer hπ.irr _ _ (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) σ g.1 _ (H.continuous_splitMatrixComponent ψ) φ φ0 h1 h2 J hJ hc η hη
    hv hvJ⟩

theorem exists_mem_Gv_iw_eq (H : FrameFacts F) {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : Spl B n w) (k) :
    ∃ x ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ x = k := by
  obtain ⟨j, -, h1, h2, -⟩ := H.iota _ hw
  let y : (LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom k
  exact ⟨j y, h1 ▸ ⟨y, rfl⟩, by ext : 1; simp [splitPlaceProjection, h2, y]⟩

theorem KL_surj (H : FrameFacts F) (Q : Hk F) (i : HeckeOperatorIndex₃ F) : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n),
    ∃ x ∈ F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1, splitPlaceProjection C i.1.2.1 x = k := fun k hk => by
  obtain ⟨x, m, e⟩ := exists_mem_Gv_iw_eq H i.2.2.1 i.1.2.1 k
  exact ⟨x, ⟨(Q.KL i _ m).2 (e ▸ hk), m⟩, e⟩

theorem hecke_scalar (H : FrameFacts F) (Q : Hk F) (hπ : Const (RationalPoints B C) τ π) (i : HeckeOperatorIndex₃ F) {σ}
    (hσ : Comp τ π i.1.2.1 σ) (t : ℂ) (ht : ∀ y : σ.Y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n), σ.π k y = y) →
      ∑ j ∈ (Q.J i).image (splitPlaceProjection C i.1.2.1), σ.π j y = t • y) {v} (hv : v ∈ π)
    (h : ∀ k ∈ F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1, act τ k v = v) : ∑ j ∈ Q.J i, act τ j v = t • v := by
  obtain ⟨φ, h2, e⟩ := H.tr hπ hσ _ inf_le_right (H.cptV _) 1 isOpen_setOf_one_hom_eq_one hv (mem_iso1.2 h)
  have hJ : ∀ j ∈ Q.J i, j ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun j hj => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (Q.reps i).1 j hj
    exact mul_mem (mul_mem ha.2 (Q.mem i)) hb.2
  clear h hv
  induction e using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, y, hy, rfl⟩ := h
    have := ht y fun k hk => by
      obtain ⟨x, hx, rfl⟩ := KL_surj H Q i k hk
      simpa using hy ⟨x, hx⟩
    rw [Finset.sum_image fun a ha b hb => Q.inj i (hJ a ha) (hJ b hb)] at this
    rw [← map_smul, ← map_smul, ← this, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h2 j (hJ j hj), ← Module.End.mul_apply, ← map_mul, H.cm _ j (hJ j hj) a ha, map_mul,
      Module.End.mul_apply]
  | zero => simp
  | add a b _ _ ha hb => simp [Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha => simp only [map_smul, ← Finset.smul_sum, ha, smul_comm c]
end
end DefiniteUnitaryGroup
end
section

open scoped Matrix Classical
open WeilDeligneTheory (Mat)

namespace DefiniteUnitaryGroup
namespace HighestWeightExistence₂

theorem irr_quot {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Representation ℂ Γ M) (v : M) (hv : v ≠ 0)
    (hs : ∀ W : Submodule ℂ M, (∀ g, ρ g v ∈ W) → W = ⊤) :
    ∃ (d : ℕ) (ξ : Γ →* Mat d ℂ) (φ : M →ₗ[ℂ] (Fin d → ℂ)), WeilDeligneTheory.Irred ξ ∧ φ v ≠ 0 ∧
      Function.Surjective φ ∧ ∀ g y, φ (ρ g y) = ξ g *ᵥ φ y := by
  obtain ⟨W, ⟨hW, hvW⟩, hmax⟩ := (wellFounded_gt (α := Submodule ℂ M)).has_min
    {W | (∀ g, W ≤ W.comap (ρ g)) ∧ v ∉ W} ⟨⊥, fun g => bot_le, by simpa using hv⟩
  let b := Module.finBasis ℂ (M ⧸ W)
  let φ : M →ₗ[ℂ] (Fin (Module.finrank ℂ (M ⧸ W)) → ℂ) := b.equivFun.toLinearMap ∘ₗ W.mkQ
  let ξ : Γ →* Mat (Module.finrank ℂ (M ⧸ W)) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.toMonoidHom.comp (ρ.quotient W hW)
  have hk : ∀ y, φ y = 0 ↔ y ∈ W := fun y => by simp [φ]
  have hsu : Function.Surjective φ := b.equivFun.surjective.comp W.mkQ_surjective
  have he : ∀ g y, φ (ρ g y) = ξ g *ᵥ φ y := fun g y =>
    (LinearMap.toMatrix_mulVec_repr b b (ρ.quotient W hW g) (W.mkQ y)).symm
  have hv0 : φ v ≠ 0 := fun h => hvW ((hk v).1 h)
  refine ⟨_, ξ, φ, ⟨?_, fun U hU => ?_⟩, hv0, hsu, he⟩
  · by_contra h
    apply hv0
    ext i
    exact absurd i.pos h
  · have hi : ∀ g, U.comap φ ≤ (U.comap φ).comap (ρ g) := fun g y hy => by
      simp only [Submodule.mem_comap, he] at hy ⊢
      exact hU g _ hy
    by_cases h : v ∈ U.comap φ
    · right
      have ht := hs (U.comap φ) fun g => hi g h
      refine eq_top_iff.2 fun u _ => ?_
      obtain ⟨y, rfl⟩ := hsu u
      exact (ht.ge Submodule.mem_top : y ∈ U.comap φ)
    · left
      have hle : W ≤ U.comap φ := fun y hy => by
        rw [Submodule.mem_comap, (hk y).2 hy]; exact U.zero_mem
      have heq : W = U.comap φ := by
        by_contra hne
        exact hmax _ ⟨hi, h⟩ (lt_of_le_of_ne hle hne)
      refine eq_bot_iff.2 fun u hu => ?_
      obtain ⟨y, rfl⟩ := hsu u
      exact (hk y).2 (heq.ge hu)

def rightTranslationRepresentation₂ (Γ : Type) [Group Γ] : Representation ℂ Γ (Γ → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun x => x * g
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [LinearMap.funLeft, mul_assoc]

theorem rightTranslation_apply₂ {Γ : Type} [Group Γ] (g : Γ) (f : Γ → ℂ) : rightTranslationRepresentation₂ Γ g f = fun x => f (x * g) := rfl

end HighestWeightExistence₂
open HighestWeightExistence₂

theorem tHW : ExistsHighestWeightRep := by
  intro n a ha
  obtain ⟨f, hf, h1, h2⟩ := hf_all a ha
  let V : Submodule ℂ (GL (Fin n) ℂ → ℂ) := Submodule.span ℂ (Set.range fun g => rightTranslationRepresentation₂ _ g f)
  have hV : ∀ g, V ≤ V.comap (rightTranslationRepresentation₂ _ g) := fun g => Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by simp⟩)
  obtain ⟨⟨U, hU, hU'⟩, hR, -⟩ := finiteDimensional_and_regular_of_mem_span (rightTranslate_mem_span_pureTensors hf)
  have : FiniteDimensional ℂ V :=
    Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact hU' h))
  have hVR : V ≤ (RegularFunctionsGL₂ n).toSubmodule := Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact hR h)
  have hfV : f ∈ V := Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨d, ξ, φ, hirr, hv, hsu, he⟩ := irr_quot ((rightTranslationRepresentation₂ _).subrepresentation V hV) ⟨f, hfV⟩
    (fun h => by
      have : f = 0 := congrArg Subtype.val h
      simp [this] at h1)
    (fun W hW => by
      have : V ≤ W.map V.subtype := Submodule.span_le.2 (by
        rintro _ ⟨h, rfl⟩
        exact ⟨_, hW h, rfl⟩)
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨z, hz, e⟩ := this y.2
      rwa [← Subtype.ext e])
  refine ⟨d, ξ, ?_, hirr, φ ⟨f, hfV⟩, hv, fun b hb => ?_⟩
  · have hm : ∀ i j, ∃ N, IsRegularWithDetPower N fun g => ξ g i j := fun i j => by
      obtain ⟨y, hy⟩ := hsu (Pi.single j 1)
      obtain ⟨l, hl⟩ := LinearMap.exists_extend (LinearMap.proj i ∘ₗ φ)
      have h3 := (finiteDimensional_and_regular_of_mem_span (rightTranslate_mem_span_pureTensors (hVR y.2))).2.2 l
      refine exists_isRegularWithDetPower_of_mem ?_
      convert h3 using 2 with g
      have h4 := LinearMap.congr_fun hl ((rightTranslationRepresentation₂ _).subrepresentation V hV g y)
      simp only [LinearMap.comp_apply, he, hy, LinearMap.proj_apply] at h4
      simpa [rightTranslation_apply₂] using h4.symm
    choose N hN using hm
    have hN' : ∀ i j, IsRegularWithDetPower (∑ p : Fin d × Fin d, N p.1 p.2) fun g => ξ g i j := fun i j =>
      (hN i j).mono (Finset.single_le_sum (f := fun p : Fin d × Fin d => N p.1 p.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j)))
    choose P hP using hN'
    exact ⟨_, P, fun g i j => hP i j g⟩
  · rw [← he, ← map_smul]
    congr 1
    ext x
    exact h2 b hb x

end DefiniteUnitaryGroup
end
