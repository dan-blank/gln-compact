import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.RationalEndomorphisms
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GenericCurve
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
open TotallyRealModularity (hp2 pl IsEllipticCurveGaloisRep SphericalWithParameterAt WeightTwoMatchingOverCM sI sE PotentialModularityGaloisCM HasIrreducibleReduction)
noncomputable section
namespace ModularityOverCMFields
def WeightZeroOrTowerImplication : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (A : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 →
  (∀ᶠ v in cofinite, (satI A v).prod = 1) → (∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0)) →
  ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}
def WtC : Prop := ∀ (k K : Fld) [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (h : k ≤ K) (A : Isob k)
  (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC h A A' → (∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0)) → ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A' w, x = (1, 0) ∨ x = (-1, 0)) ∧
  (IsWeakAutomorphicInduction h A' A → (∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A' w, x = (1, 0) ∨ x = (-1, 0)) → ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0))
def SphericalBaseChangeExactCM : Prop := ∀ (k K : Fld) [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (h : k ≤ K) (A : Isob k)
  (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.rank A = 2 → WBC h A A' → ∀ P hP,
  (AutomorphicTensorProduct.SphI A (pt k P hP).v → AutomorphicTensorProduct.SphI A' (pt K P hP).v) ∧ (loc k P ≤ Gal K →
    (AutomorphicTensorProduct.SphI A' (pt K P hP).v → AutomorphicTensorProduct.SphI A (pt k P hP).v) ∧ (AutomorphicTensorProduct.SphI A (pt k P hP).v → sI A' P hP = sI A P hP))
def Seed : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) θ σ (T : Rep 2 (Ol l)),
  IsDihedralCMDatum F M θ σ T → Irr (Gal F) (red T) →
  ∃ π : Cusp F (Fin 2), W0 π ∧ ∀ P hP, Sph π P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι F P T (hp2 π P hP))
def SeedOf : Prop := TotallyRealModularity.CentralCharacterFromSatake → TotallyRealModularity.CuspCM → WeightZeroOrTowerImplication → WtC → Seed
def Chain : Prop := ∃ C : ℕ, ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F : Fld) [NumberField F] (U : Set (Ideal Zb))
  (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')) (ι : Ql l ≃+* ℂ), LiftingChainData C F U R S → ∃ π : Cusp F (Fin 2), Lev U π ∧
    Irr (Gal F) (red R) ∧ ∀ P hP, Cmp l F {l'} U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def ChainOf : Prop := Lift' → WeightZeroTempered → Seed → ImIrr → Chain
section
variable (F : Fld) [NumberField F] (good : TotallyRealModularity.Pl F → Prop) (s : TotallyRealModularity.Pl F → Multiset ℂ)
def PotentialModularitySplitPlaces₂ : Prop := ∀ Z : Finset (Ideal Zb), (∀ P ∈ Z, ∃ hP, good (pl F P hP)) →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (π : Cusp K (Fin 2)) (B : Finset ℕ), F ≤ K ∧ W0 π ∧
    (∀ P hP, Off B P → Dec P ≤ Gal K → SphericalWithParameterAt F s π P hP) ∧
    ∀ P ∈ Z, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal K ∧ ∀ hP, SphericalWithParameterAt F s π (g • P) hP
def ModularAtGoodPlaces : Prop := ∃ π : Cusp F (Fin 2), W0 π ∧ ∀ P hP, good (pl F P hP) → SphericalWithParameterAt F s π P hP
end
def ForallCMSatakeData (p : ∀ (F : Fld) [NumberField F], (TotallyRealModularity.Pl F → Prop) → (TotallyRealModularity.Pl F → Multiset ℂ) → Prop) : Prop :=
  ∀ (F : Fld) [NumberField F] [IsCMField F] good s, (∀ᶠ v in cofinite, good v) → p F good s
def PotentialModularityGaloisCMField : Prop := ForallCMSatakeData fun F _ good s =>
  ∀ (l : ℕ) [Fact l.Prime] ι (R : Rep 2 (Ol l)), HasIrreducibleReduction F s ι R → PotentialModularitySplitPlaces₂ F good s → PotentialModularityGaloisCM F good s
def PotentialModularityGaloisImplication : Prop := TotallyRealModularity.ChebotarevDegreeOne₂ → TotallyRealModularity.CuspCM → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → PotentialModularityGaloisCMField
def EGc : Prop := ForallCMSatakeData fun F _ good s => (∀ᶠ v in cofinite, (s v).prod = 1) → PotentialModularityGaloisCM F good s → ModularAtGoodPlaces F good s
def EGcOf : Prop := TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → CyclicBaseChange.BcF → TotallyRealModularity.TrEq → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealModularity.CentralCharacterFromSatake → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → EGc
def AllK (p : ∀ (K : Fld) [NumberField K], WeierstrassCurve K → Prop) : Prop :=
  ∀ (K : Fld) [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
    HasUniformlyBigImage K (W.map (algebraMap K Qb)) → p K W
def ModularAtConjugateGoodPlaces : Prop := AllK fun K _ W => ∃ π : Cusp K (Fin 2), W0 π ∧ ∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP
def Mod2Of : Prop := TotallyRealModularity.GoodModelsExist → Setup → Chain → PotentialModularityGaloisCMField → EGc → ModularAtConjugateGoodPlaces
def MatchingExtendsToAllGoodPlaces : Prop := AllK fun K _ W => ∀ π : Cusp K (Fin 2), W0 π → (∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP) →
  ∀ P hP, TotallyRealModularity.Good W (pl K P hP) → SphericalWithParameterAt K (sE W) π P hP
def Loc4Of : Prop := LGp → MatchingExtendsToAllGoodPlaces
def IsIsobaricModular (K : Fld) [NumberField K] (W : WeierstrassCurve K) (A : Isob K) : Prop := AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧
  (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
  ∀ P hP, TotallyRealModularity.Good W (pl K P hP) → AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ sI A P hP = sE W (pl K P hP)
def IsobaricModularityOverCMFields : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic], ∃ A, IsIsobaricModular K W A
def ModFOf : Prop := TotallyRealModularity.X.CMCriterionAlgClosure → EllipticTateModule.UnitaryHeckeCharacterCM.T.CMAssemblyOverSubfield → BigImageTrichotomyCM → ModularAtConjugateGoodPlaces → MatchingExtendsToAllGoodPlaces → IsobaricModularityOverCMFields
def EllipticModularityOverCMFields : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  EllipticTateModule.IsModular W ∧ TotallyRealModularity.HasseWeil W
def ModTOf : Prop := EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire → IsobaricModularityOverCMFields → EllipticModularityOverCMFields
def STc : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  IsCuspModular W → ¬ TotallyRealModularity.IsOfCMType W → TotallyRealModularity.SatoTate W
def SatoTateCMFieldImplication : Prop := CyclicBaseChange.SatoTateGL2 → CyclicBaseChange.PrimeIdeal → TotallyRealModularity.GoodModelsExist → TotallyRealModularity.Quad → STc
def TwoCharactersForceCM : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  TwoChars W → EllipticTateModule.HasComplexMultiplication₂ W
def MainOf : Prop := EllipticModularityOverCMFields → STc → Main ∧ (TotallyRealModularity.SerreCMCriterion → TwoCharactersForceCM → ModularityOverCMViaEndomorphismRing)
end ModularityOverCMFields
end
end
section
open scoped Classical
open NumberField Filter Topology Polynomial
noncomputable section
namespace ModularityOverCMFields
namespace RankTwoSumDichotomy
open TotallyRealModularity TotallyRealModularity.SatoTateDeduction
variable {K : Type} [Field K] [NumberField K]

theorem inf_count {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {τ : K →+* ℂ} {l : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter τ φ l) :
    Multiset.card l = n := by
  by_cases hr : (InfinitePlace.mk τ).IsReal
  · exact (h.1 (InfinitePlace.Completion.ringEquivRealOfIsReal hr)).1
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 hr
    have hc0 : Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc) :=
      (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous
    have hv : ∀ x : K, InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
        (algebraMap K (InfinitePlace.mk τ).Completion x) = (InfinitePlace.mk τ).embedding x := fun x =>
      InfinitePlace.Completion.extensionEmbedding_coe _ _
    rcases InfinitePlace.embedding_mk_eq τ with h1 | h1
    · exact (h.2 _ hc0 fun x => by rw [hv, h1]).1
    · refine (h.2 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).trans
        Complex.conjAe.toRingEquiv) (Complex.continuous_conj.comp hc0) fun x => ?_).1
      simp [h1, ComplexEmbedding.conjugate_coe_eq]

theorem sat_zero {S : RamanujanSelberg.RealIsobaricSum K} (hu : S.Unitary) {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters v a) :
    ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, hb, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [hu i]
  simp

theorem inf_zero {S : RamanujanSelberg.RealIsobaricSum K} (hu : S.Unitary) {τ : K →+* ℂ} {a : Multiset ℂ} (h : S.HasIsobaricInfinitesimalCharacter τ a) :
    ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.HasInfinitesimalCharacter τ (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, hb, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [hu i]
  simp

theorem r_two (S : RamanujanSelberg.RealIsobaricSum K) (h : S.rank = 2) : S.r = 1 ∨ S.r = 2 := by
  have h1 : S.r ≤ S.rank := by
    have : ∑ _i : Fin S.r, 1 ≤ ∑ i, (S.f i).n := Finset.sum_le_sum fun i _ => (S.f i).pos
    simpa [RamanujanSelberg.RealIsobaricSum.rank] using this
  have h0 : S.r ≠ 0 := by
    intro h0
    obtain ⟨r, f, x⟩ := S
    dsimp only at h0
    subst h0
    simp [RamanujanSelberg.RealIsobaricSum.rank] at h
  omega

theorem split {W : WeierstrassCurve K} (h : EllipticTateModule.IsModular W) : IsCuspModular W ∨ TwoChars W := by
  obtain ⟨S, hr, hu, hi, hs⟩ := h
  rcases r_two S hr with h1 | h1
  · obtain ⟨r, f, x⟩ := S
    dsimp only at h1
    subst h1
    refine Or.inl ⟨f 0, by simpa [RamanujanSelberg.RealIsobaricSum.rank] using hr, fun τ => ?_, fun v hv => ?_⟩
    · obtain ⟨b, hb, he⟩ := inf_zero hu (hi τ)
      rw [Fin.sum_univ_one] at he
      rw [he]
      exact hb 0
    · obtain ⟨α, β, hsat, hab, ha⟩ := hs v hv
      obtain ⟨b, hb, he⟩ := sat_zero hu hsat
      rw [Fin.sum_univ_one] at he
      exact ⟨α, β, by rw [he]; exact hb 0, hab, ha⟩
  · obtain ⟨r, f, x⟩ := S
    dsimp only at h1
    subst h1
    have hn : (f 0).n + (f 1).n = 2 := by simpa [RamanujanSelberg.RealIsobaricSum.rank, Fin.sum_univ_two] using hr
    have p0 := (f 0).pos
    have p1 := (f 1).pos
    have h0 : (f 0).n = 1 := by omega
    have h2 : (f 1).n = 1 := by omega
    refine Or.inr ⟨f 0, f 1, h0, h2, fun τ => ?_, fun v hv => ?_⟩
    · obtain ⟨b, hb, he⟩ := inf_zero hu (hi τ)
      rw [Fin.sum_univ_two] at he
      obtain ⟨s, hs0⟩ := Multiset.card_eq_one.1 ((inf_count (hb 0)).trans h0)
      obtain ⟨t, ht0⟩ := Multiset.card_eq_one.1 ((inf_count (hb 1)).trans h2)
      refine ⟨s, t, hs0 ▸ hb 0, ht0 ▸ hb 1, ?_⟩
      rw [he, hs0, ht0]
      rfl
    · obtain ⟨α, β, hsat, hab, ha⟩ := hs v hv
      obtain ⟨b, hb, he⟩ := sat_zero hu hsat
      rw [Fin.sum_univ_two] at he
      obtain ⟨s, hs0⟩ := Multiset.card_eq_one.1 ((hb 0).1.trans h0)
      obtain ⟨t, ht0⟩ := Multiset.card_eq_one.1 ((hb 1).1.trans h2)
      rw [hs0, ht0] at he
      have e1 := congrArg Multiset.sum he
      have e2 := congrArg Multiset.prod he
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, Multiset.sum_add, Multiset.prod_add] at e1 e2
      exact ⟨s, t, hs0 ▸ hb 0, ht0 ▸ hb 1, by rw [← e2, hab], by rw [← e1, ha]⟩

theorem frobeniusRoots_eq_satake_pair {W : WeierstrassCurve K} {v : RamanujanSelberg.Pl K} {α β : ℂ} (hab : α * β = 1)
    (ha : ((√(TotallyRealModularity.q v) : ℝ) : ℂ) * (α + β) = TotallyRealModularity.a W v) : TotallyRealModularity.sE W v = {α, β} := by
  have hq : ((√(TotallyRealModularity.q v) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast q_pos v))
  have ht : (TotallyRealModularity.a W v : ℂ) / (√(TotallyRealModularity.q v) : ℝ) = α + β := by
    rw [← ha, mul_div_cancel_left₀ _ hq]
  have hp : (X ^ 2 - C (α + β) * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    have h1 : (1 : ℂ[X]) = C α * C β := by rw [← C_mul, hab, C_1]
    rw [h1, C_add]
    ring
  rw [TotallyRealModularity.sE, ht, hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]
  rfl
end RankTwoSumDichotomy
open RankTwoSumDichotomy TotallyRealModularity TotallyRealModularity.SatoTateDeduction

theorem satoTate_cmField_implication (hDn : RamanujanSelberg.Dn) : SatoTateCMFieldImplication := by
  intro hST hPI hGM hQ F _ _ _ W _ hM hCM
  obtain ⟨f, hn, hinf, hs⟩ := hM
  have hsat : ∀ v, Good W v → RamanujanSelberg.Sat v f.φ (sE W v) := fun v hv => by
    obtain ⟨α, β, h1, h2, h3⟩ := hs v hv
    rwa [frobeniusRoots_eq_satake_pair h2 h3]
  have hg : ∀ᶠ v in cofinite, Good W v := (hGM F W).2
  have hU : CyclicBaseChange.Unr f := hg.mono fun v hv => ⟨_, hsat v hv⟩
  have hτ : ∃ τ s t, RamanujanSelberg.HasInfinitesimalCharacter (τ : F →+* ℂ) f.φ {s, t} ∧ s ≠ t :=
    ⟨(Classical.arbitrary (InfinitePlace F)).embedding, 1 / 2, -1 / 2, hinf _, by norm_num⟩
  have hfull := (hST F (Or.inr inferInstance) f hn hU (not_dihedral_of_not_cmType hDn hQ hsat hg hCM) hτ).2.2
  intro x y hx hxy hy
  have hd := hfull 1 (cenOrd hsat hg) 1 (by norm_num) x y hx hxy hy
  have hd2 := hd.comp tendsto_natCast_atTop_atTop
  have hD := den_top hPI F
  have hB : {v : Pl F | ¬ Good W v}.Finite := Filter.eventually_cofinite.1 hg
  rw [Nat.cast_one, inv_one, one_mul] at hd2
  refine tend_aux (N := fun X : ℕ => ({v : Pl F | q v ≤ X ∧ ∃ α β, RamanujanSelberg.Sat v f.φ {α, β} ∧ α * β = (1 : ℂ) ^ 2 ∧
    ∃ t ∈ Set.Icc x y, α + β = 1 * ((t : ℝ) : ℂ)}.ncard : ℝ)) (B := ({v : Pl F | ¬ Good W v}.ncard : ℝ)) hD ?_ ?_
  · refine hd2.congr fun X => ?_
    simp only [Function.comp, q_le]
  · filter_upwards [hD.eventually_gt_atTop 0] with X hX
    have hfin : {v : Pl F | q v ≤ X}.Finite := Set.finite_of_ncard_pos (by exact_mod_cast hX)
    refine ncard_diff (hfin.subset fun v h => h.1) (hfin.subset fun v h => h.1) hB ?_ ?_
    · rintro v ⟨h1, h2⟩
      by_cases hv : Good W v
      · exact Or.inl ⟨h1, hv, (good_iff hDn hsat hv x y).1 h2⟩
      · exact Or.inr hv
    · rintro v ⟨h1, h2, h3⟩
      exact Or.inl ⟨h1, (good_iff hDn hsat h2 x y).2 h3⟩

theorem mainOf : MainOf := by
  intro hT hS
  refine ⟨fun K _ _ _ W _ => ?_, fun hC h2 K _ _ _ W _ => ?_⟩
  · obtain ⟨h1, h3⟩ := hT K W
    refine ⟨split h1, h3, fun hc ht => ?_⟩
    rcases split h1 with h | h
    · exact hS K W h hc
    · exact absurd h ht
  · obtain ⟨h1, h3⟩ := hT K W
    refine ⟨h1, h3, fun hn => ?_⟩
    have hc : ¬ TotallyRealModularity.IsOfCMType W := fun h => hn (hC K W h)
    rcases split h1 with h | h
    · exact ⟨h, hS K W h hc⟩
    · exact absurd (h2 K W h) hn
end ModularityOverCMFields
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas
def lg (e : Fin 3 → Qb) : WeierstrassCurve Qb :=
  ⟨0, -(e 0 + e 1 + e 2), 0, e 0 * e 1 + e 0 * e 2 + e 1 * e 2, -(e 0 * e 1 * e 2)⟩
def lam (e : Fin 3 → Qb) : Qb := (e 1 - e 0) / (e 2 - e 0)
def cc {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) (a : Qb) : Qb := ∏ T ∈ C.erase 0, (xc T - a)
structure Quo (e e' : Fin 3 → Qb) (C : Finset (Pt (lg e))) (φ : Pt (lg e) →+ Pt (lg e')) : Prop where
  ker : ∀ P, P ∈ C ↔ φ P = 0
  onto : Function.Surjective φ
  rat : ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb, {P : Pt (lg e) | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧
    q₂.eval ![x, y] ≠ 0 ∧ ∃ h', φ P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite
  nrm : ∀ P ∉ C, ∀ i, xc (φ P) - e' i = (∏ T ∈ C, (xc (P + T) - e i)) / cc C (e i)
def DistinctRoots (e : Fin 3 → Qb) : Prop := e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 1 ≠ e 2
def Sub {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) : Prop := 0 ∈ C ∧ (∀ S ∈ C, ∀ T ∈ C, S + T ∈ C) ∧ Odd C.card
def Comp : Prop := (∀ (e e' e'' : Fin 3 → Qb) (C : Finset (Pt (lg e))) (C' : Finset (Pt (lg e'))) (D : Finset (Pt (lg e)))
    φ ψ, DistinctRoots e → DistinctRoots e' → Quo e e' C φ → Quo e' e'' C' ψ → (∀ P, P ∈ D ↔ φ P ∈ C') → Quo e e'' D (ψ.comp φ)) ∧
  (∀ (e e' : Fin 3 → Qb) (D : Finset (Pt (lg e))) φ (n : ℕ), DistinctRoots e → Odd n → (∀ P, P ∈ D ↔ n • P = 0) →
    Quo e e' D φ → lam e' = lam e) ∧
  (∀ (e e' : Fin 3 → Qb) (C : Finset (Pt (lg e))) φ, DistinctRoots e → Quo e e' C φ →
    lam e' = lam e ^ C.card * (cc C (e 2) / cc C (e 1)) ^ 2) ∧
  ∀ e e' : Fin 3 → Qb, DistinctRoots e → DistinctRoots e' → lam e = lam e' → ∃ ψ : Pt (lg e') →+ Pt (lg e), Function.Bijective ψ ∧
    ∃ u r : Qb, u ≠ 0 ∧ (∀ i, e i = u ^ 2 * e' i + r) ∧ ∀ x y h, ∃ h', ψ (.some x y h) = .some (u ^ 2 * x + r) (u ^ 3 * y) h'
end ModularityOverCMFields.CurveReductionLemmas
end
end
