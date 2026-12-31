import Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Functoriality.SmallRank.Assembly.ClosedImplications.Part20
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange.E.S
open CyclicBaseChange.Top
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.S.tmp : ExponentsAndTemperedness := TripleLFunctionLocal.tmp (CMBaseChange.temperedOfUnitarySupport_holds (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).core) (CMBaseChange.t4F (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).core (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).tt2) (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).t4i
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.S.tri : TripleProductLFunction₂ := TripleLFunctionLocal.tri (ClosedImplications.AutomorphicImplications.Top.inn hGA1) (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).sch (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).t3F (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).toOp1.T1c (CMBaseChange.uni (ClosedImplications.AutomorphicImplications.Top.inn hGA1)) (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).mb RankinSelbergTheory.Main.ms CyclicBaseChange.C.pQ
  (SolubleTowers.infTc (ClosedImplications.AutomorphicImplications.Top.inn hGA1) (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).mb) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds)
end CyclicBaseChange.E.S
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
open AutomorphicRepresentationsGL (Cusp RP CP)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S
open ArchimedeanIntegralMajorant
open DedekindConjecture (Pure)
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.S.arch (hc : ArchimedeanConvergence) (ha : SelfDualEulerProduct) (hf : FinitePlacesStatement) : ArchFunctionalEquation := by
  intro k _ _ n ν σ τ φ φ' w w' W W' P Pd e u l z e' u' l' z' l₀ t hn hν uσ uτ p p' h0 h0' gw gw' hPd Iσ Iτ hz s s0 s1
  have hx : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).mb
  have wc := p.2.2.2.2.1
  have wc' := p'.2.2.2.2.1
  obtain ⟨cg, -, -⟩ := hc k n hn inferInstance
  have tc : ∀ {f : ArchimedeanGL₃ k n → ℂ}, Continuous f → Continuous (archimedeanDualFunction f) := fun c => c.comp (continuous_const.mul ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.continuous_archimedeanInvTranspose)
  let F₁ : (CP k → ℝ) → ℂ := fun t => sg τ * sJ n l₀ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l₀) (-t) (1 - s)
  let F₂ : (CP k → ℝ) → ℂ := fun t => gI l l' z z' l₀ t s * TwistedArchimedeanZetaIntegral ν w w' P l₀ t s
  have c1 : Continuous F₁ := continuous_const.mul ((cont_t hn hν (tc wc) (tc wc') (cg w gw) (cg w' gw') Pd (-l₀)
    (show 0 < (1 - s).re by simp; linarith)).comp continuous_neg)
  have c2 : Continuous F₂ := (continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t : CP k → ℝ => (t, s)) (continuousAt_archimedeanGammaFactor l₀ t hz s0 s1) (by fun_prop)).mul (cont_t hn hν wc wc' gw gw' P l₀ s0)
  have cl : IsClosed {t | F₁ t = F₂ t} := isClosed_eq c1 c2
  have hk : ∀ (t' : CP k → ℝ) (ξ : AutomorphicRepresentationsGL.Hecke k) (e₀ : RP k → ℕ) (u₀ : RP k → ℂ), ArchimedeanWhittakerTheory.UHe ξ → ArchimedeanWhittakerTheory.HasHeckeInfinityType ξ e₀ u₀ l₀ (fun w => t' w * Complex.I) → F₁ t' = F₂ t' := by
    intro t' ξ e₀ u₀ uξ hξ
    have p₁ := pure_tw hξ uξ p'
    have uτ₁ : (τ.tw ξ).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary τ ξ uξ uτ
    have h₀₁ : (fun g => φ' g * cX ξ g) ≠ 0 := fun zz => h0' (funext fun g => by
      have h := congrFun zz g
      have c0 : cX ξ g ≠ 0 := fun c => by
        have := norm_cX_eq_one uξ g
        simp [c] at this
      simpa [c0] using h)
    have gw₁ : Gd fun x => w' x * ArchimedeanDetTwist l₀ t' x := fun ε hε N => (gw' ε hε N).imp fun C h g => by
      rw [norm_mul, norm_Xt_eq_one, mul_one]; exact h g
    have I₁ := RankinSelbergTheory.CuspFormTwists.ind_tw Iτ (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd k ξ _ _ _ _ uξ hξ).2
    have key := twistedArchimedeanZetaIntegral_functional_equation hc ha hf hx hn hν uσ uτ₁ p p₁ h0 h₀₁ gw gw₁ hPd Iσ I₁
      (fun v a => ⟨(hz v a).1, by simp [(hz v a).2]⟩) s0 s1
    rw [sg_hecke_twist_eq hn, ZI_tilI_mul_Xt, twistedArchimedeanZetaIntegral_mul_detTwist] at key
    have eg : gI l (fun w i => l' w i + l₀ w) z (fun w i => z' w i + t' w * Complex.I) 0 0 s = gI l l' z z' l₀ t' s := by
      simp [gI, add_assoc]
    rw [eg] at key
    show sg τ * sJ n l₀ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l₀) (-t') (1 - s) = gI l l' z z' l₀ t' s * TwistedArchimedeanZetaIntegral ν w w' P l₀ t' s
    rw [← key]
    ring
  have dn := ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k (fun _ => 0) l₀
  have dn' := (Function.Surjective.denseRange (f := (Prod.snd : (RP k → ℝ) × (CP k → ℝ) → CP k → ℝ))
    fun t => ⟨(0, t), rfl⟩).dense_image continuous_snd dn
  have hfin : t ∈ {t | F₁ t = F₂ t} := cl.closure_subset_iff.2 (by
    rintro _ ⟨x, ⟨ξ, uξ, hξ⟩, rfl⟩
    exact hk _ ξ _ _ uξ hξ) (dn' t)
  exact hfin
end CyclicBaseChange.E.S
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange.E
open S
namespace S
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.S.quad' : GoodPairsStatement := quad (foldingMellinInversion_of_whittakerL1Bound wl1) flip (selfDualEulerProduct_of_whittakerL1Bound wl1) fin conv ((FurtherClosedImplications.FurtherAutomorphicImplications.E.S.arch hGA1) conv (selfDualEulerProduct_of_whittakerL1Bound wl1) fin) shift (FurtherClosedImplications.FurtherAutomorphicImplications.E.S.tri hGA1)
end S
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.spec : SpectralSidesAgree₂ := spec_of hom tok kex (termwiseIntegration_of_whittaker_L1 wl1) sharpGaugeDensity_holds (lim wl1) (FurtherClosedImplications.FurtherAutomorphicImplications.E.S.tmp hGA1) (FurtherClosedImplications.FurtherAutomorphicImplications.E.S.quad' hGA1) S.bad'
end CyclicBaseChange.E
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct LocalLanglandsCorrespondence UnramifiedSupportDatum
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.dat : BaseChangeDichotomy := fun F L _ _ h π tr r un => by
  have I := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have S := (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).sch
  have fin : {v | ¬ SphI {π} v}.Finite := sph_ev I {π}
  choose M fM hM using fun v => lev (ptV F v) {π}
  obtain ⟨N, fN, nN, hN⟩ := exists_big (fun i : Option fin.toFinset => Option.rec L (fun v => M v.1) i) (by
    rintro (_ | v)
    exacts [(inferInstance : FiniteDimensional ℚ L), fM _])
  have nf : NumberField N := { to_finiteDimensional := fN }
  have gL : Gal N ≤ Gal L := hN none
  have FN : F ≤ N := h.trans (by
    have := IntermediateField.fixedField_le gL
    rwa [Gal, Gal, InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at this)
  refine ⟨N, nf, fin.toFinset, ⟨FN, fun g _ a ha => nN.conj_mem a ha g⟩, fun v => fin.mem_toFinset, ?_⟩
  intro k _ _ _ h' n _ tw _ hd
  have uπ : AutomorphicTensorProduct.Unit {π} := fun τ m => by rw [Multiset.mem_singleton.1 m]; exact un
  obtain ⟨A, rA, hu, hs⟩ := (ClosedImplications.SO.M.bct hGA1) n F k h' ((SolubleTowers.twF.2.2.2.2.2.1 F).1 tr) tw {π}
  obtain ⟨uA, -, iA⟩ := hu uπ
  have r2 : rank A = 2 := by rw [rA]; simpa [rank] using r
  refine ⟨A, ⟨uA, r2, hs, iA⟩, ?_⟩
  rcases two_cases A CF.rk (fun a _ => a.2) r2 with ⟨σ, rfl, rσ⟩ | ⟨a, b, rfl, ra, rb⟩
  swap
  · exact .inr (by simp [ra, rb])
  have uσ := uA σ (Multiset.mem_singleton_self σ)
  have wb : WBC h' {π} {σ} := (BaseChangeAndInduction.eventually_placeUnder (h := h') (sph_ev I {π})).mono fun w s => (hs w s).2
  have e := ((ClosedImplications.AutomorphicImplications.Top.o3 hGA1).X2' F k h' tr (.inr ‹_›) {π} {σ} uπ uA).1 wb
  have dec : ∀ w, und h' w ∈ fin.toFinset → ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = w.asIdeal → Dec P ⊓ Gal k ≤ Gal N :=
    fun w m P hP o => hd P hP (by
      rw [← PolarisedDeformation.ke.under_place_point_of_le F k P hP h', show (PolarisedDeformation.pt k P hP).v = w from IsDedekindDomain.HeightOneSpectrum.ext o]
      exact m)
  have u : ∀ w, UnrS (isobaricSupport {σ} w) := fun w => by
    by_cases m : und h' w ∈ fin.toFinset
    · have ow := ExponentsOverExtension.over_placeBelow h' w
      have P := TotallyRealFunctoriality.x2.par_res S (ClosedImplications.AutomorphicImplications.Top.o3 hGA1).recT (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).smF (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).recS h' {π} {σ} uπ uA e ow
      have o := _root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow
      have W : continuous_galois_character_reciprocity.SupportCharacterSum (ptV k w) (isobaricSupport {σ} w) = restrictConjCharacter (ptV k w).W _ (wI (ptV F (und h' w)) {π}) :=
        (rect.isobaricChar_eq_sum_isobaricSupport S I.glob (ClosedImplications.AutomorphicImplications.Top.o2 hGA1).recS (ptV k w) {σ}).symm.trans ((congrArg (chP _) P).trans (ParameterRestrictionInduction₂.paramChar_restrict_of_over o _))
      have key : ∀ g ∈ LocalInertiaGroup k (ptV k w).P, continuous_galois_character_reciprocity.SupportCharacterSum (ptV k w) (isobaricSupport {σ} w) g = wI (ptV F (und h' w)) {π} 1 := fun g hg => by
        rw [W, restrictConjCharacter_of_mem ((weil.le (ptV k w)).1 hg)]
        refine hM _ _ (o.memI.1 (o.leI hg)) (hN (some ⟨_, m⟩) ?_)
        simpa using nN.conj_mem g (dec w m _ (ptV k w).max (ptV k w).ov ⟨Ine_le_Dec _ hg.1, hg.2⟩) _⁻¹
      exact unramified_of_inertia_character_eq S (cus_supI_isobaric _ _) fun g hg => (key g hg).trans (key 1 (one_mem _)).symm
    · have s := (hs w (by simpa using m)).1 σ (Multiset.mem_singleton_self σ)
      simpa [isobaricSupport] using CMBaseChange.unramified_support_of_spherical I s
  obtain ⟨D, rfl, hD⟩ := dat_ex I S σ rσ uσ ((ClosedImplications.AutomorphicImplications.Top.o2 hGA1).tensorSymmetricClause_cmField k ⟨σ.1, σ.2, uσ⟩ (.inr ‹_›) (by show σ.rk ≤ 5; omega)) u
  refine .inl ⟨D, rfl, fun v hv => ?_⟩
  have m : und h' v ∈ fin.toFinset := fin.mem_toFinset.2 fun s => hD v hv (hs v s).1
  refine ⟨m, (BaseChangeAndInduction.Q.splitIn_iff _ v).2 fun P hP o g hg => ?_⟩
  rw [show Gal (L ⊔ k) = Gal L ⊓ Gal k from IntermediateField.fixingSubgroup_sup]
  exact ⟨gL (dec v m P hP o hg), hg.2⟩
end CyclicBaseChange.E
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField
namespace CyclicBaseChange.E
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.E.patch (t : TowerTranslation) : TotallyComplexPatching₂ :=
  TowerPatching.patch_of (ClosedImplications.SO.M.I hGA1) (SolubleTowers.wXb (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.nonunitary_of_hypothesis hGA1) (FurtherClosedImplications.FurtherAutomorphicImplications.C.acTC hGA1)
    (CyclicBaseChange.C.infCharCompatibility_of_arthurClozel CyclicBaseChange.C.SolubleTransferFields.upC (ClosedImplications.SO.M.I hGA1) (ClosedImplications.SO.M.infO hGA1) ((ClosedImplications.AutomorphicImplications.C.auxiliary_case_of_hypotheses hGA1) CyclicBaseChange.C.centralCharacter_aux_statement) SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF) SolubleTowers.cmp SolubleTowers.twF t
end CyclicBaseChange.E
end
