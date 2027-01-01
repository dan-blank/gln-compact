import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Functoriality.SmallRank.LFunctions.MirabolicIntegrals.AdelicCharacters
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinOverTowers
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A.UnitaryCuspFormDual
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n : ℕ}
theorem cc_unit {π : Cusp k (Fin n)} {ω : Hecke k} (h : π.IsCC ω) (u : π.Unitary) : ω.cusp.Unitary := by
  obtain ⟨s, s0, hs⟩ := u
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have := (h φ p _ g).symm.trans (hs φ p 1 g)
  refine Hecke.unitary_of ω ?_
  rw [mul_left_injective₀ q this, Complex.norm_exp]; simp [s0]
theorem sph_cc (G : BaseChangeAndInduction.Glob) {π : Cusp k (Fin n)} (hn : 0 < n) {ω : Hecke k} (h : π.IsCC ω) (v : AutomorphicTensorProduct.Pl k) (s : (π.loc v).Sph) :
    (ω.cusp.loc v).Sph ∧ sat (ω.cusp.loc v) = {(sat (π.loc v)).prod} := by
  obtain ⟨t, a, b⟩ := BaseChangeAndInduction.LocalBaseChange₃.cc_sph G (cf π hn) v s
  have L := (LocalCoefficients.locF_holds k n π v).2.2.2.2.2.1 _ h
  have e := (BaseChangeAndInduction.cc_cl (x := ptV k v) (LocalCoefficients.locF_holds k n π v).1.1 L).symm
  have e' : BaseChangeAndInduction.lch ω v = BaseChangeAndInduction.nu _ t := e.trans a
  obtain ⟨s', e2⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.sat_hecke G ω v e'
  exact ⟨s', e2.trans (by rw [b])⟩
theorem sat_char (G : BaseChangeAndInduction.Glob) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) (s : (χ.cusp.loc v).Sph) :
    sat (χ.cusp.loc v) = {(BaseChangeAndInduction.lch χ v (SymplecticTransfer.unif v) : ℂ)} := by
  obtain ⟨t, a, -⟩ := BaseChangeAndInduction.LocalBaseChange₃.cc_sph G (cf χ.cusp one_pos) v s
  have L := (LocalCoefficients.locF_holds k 1 χ.cusp v).2.2.2.2.2.1 _ χ.isChar.isCentralCharacter_of_isChar
  have e := (BaseChangeAndInduction.cc_cl (x := ptV k v) (LocalCoefficients.locF_holds k 1 χ.cusp v).1.1 L).symm
  have e' : BaseChangeAndInduction.lch χ v = BaseChangeAndInduction.nu _ t := e.trans a
  rw [(BaseChangeAndInduction.QuadraticCharacterInduction.sat_hecke G χ v e').2, e']
  exact congrArg _ (BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k v) t).symm
theorem exp_eq {a b : ℂ} (h : ∀ t : ℝ, Complex.exp (t * a) = Complex.exp (t * b)) : a = b := by
  have d : ∀ c : ℂ, HasDerivAt (fun t : ℝ => Complex.exp (t * c)) c 0 := fun c => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const c).cexp
  exact (d a).unique ((funext h : (fun t : ℝ => Complex.exp (t * a)) = _) ▸ d b)
theorem holomorphicExponents_dual (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    pz (restrictRealParameterToComplex (SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ)) = (pz (restrictRealParameterToComplex φ)).map (-·) := by
  induction φ using Multiset.induction_on with
  | empty => simp [pz, restrictRealParameterToComplex, SymmetricPowerDeduction.Loc.dualP]
  | cons a φ ih =>
    have e : ∀ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ), ∀ b, pz (restrictRealParameterToComplex (b ::ₘ ψ)) = pz (restrictRealParameterToComplex {b}) + pz (restrictRealParameterToComplex ψ) := fun ψ b => by
      simp [pz, restrictRealParameterToComplex, Multiset.cons_bind]
    have d : SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) (a ::ₘ φ) = (WeilDeligneTheory.locR.dual a.1, -a.2) ::ₘ SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) φ := by
      simp [SymmetricPowerDeduction.Loc.dualP]
    rw [d, e, e _ a, ih, Multiset.map_add]
    congr 1
    obtain ⟨⟨c, t⟩ | ⟨c, t⟩, x⟩ := a
    · simp [pz, restrictRealParameterToComplex, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual]; ring
    · simp only [pz, restrictRealParameterToComplex, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual]
      simp [Multiset.insert_eq_cons]
      have h1 : ∀ a b a' b' : ℂ, a = b' → b = a' → a ::ₘ ({b} : Multiset ℂ) = a' ::ₘ {b'} := fun a b a' b' h h' => by
        subst h h'; exact Multiset.pair_comm _ _
      exact h1 _ _ _ _ (by ring) (by ring)
theorem inf_dual (π : Cusp k (Fin n)) (τ : k →+* ℂ) : π.dual.inf τ = (π.inf τ).map (-·) := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [((LocalCoefficients.locInf k n π).1 _).2.1]; exact holomorphicExponents_dual _
  · rw [((LocalCoefficients.locInf k n π).2 _).2.1]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by push_cast; ring
  · rw [((LocalCoefficients.locInf k n π).2 _).2.1]
    simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by push_cast; ring
theorem holomorphicExponents_sum (φ : Multiset (ℤ × ℂ)) : (pz φ).sum = (φ.map (·.2)).sum + (((φ.map (·.1)).sum : ℤ) : ℂ) / 2 := by
  induction φ using Multiset.induction_on with
  | empty => simp [pz]
  | cons a φ ih => simp only [pz, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; rw [ih]; push_cast; ring
theorem antiholomorphicExponents_sum (φ : Multiset (ℤ × ℂ)) : (antiholomorphicExponents φ).sum = (φ.map (·.2)).sum - (((φ.map (·.1)).sum : ℤ) : ℂ) / 2 := by
  induction φ using Multiset.induction_on with
  | empty => simp [antiholomorphicExponents]
  | cons a φ ih => simp only [antiholomorphicExponents, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; rw [ih]; push_cast; ring
theorem inf_cc {π : Cusp k (Fin n)} {ω : Hecke k} (h : π.IsCC ω) (τ : k →+* ℂ) : ω.cusp.inf τ = {(π.inf τ).sum} := by
  have co : ∀ w : CP k, ω.cusp.parC w = {(((π.parC w).map (·.1)).sum, ((π.parC w).map (·.2)).sum)} := fun w =>
    ω.complexParam_cusp_eq LocalCoefficients.locInf w _ _ fun z => by
      rw [← ((LocalCoefficients.locInf k n π).2 w).2.2.2 ω h z, ← AutomorphicRepresentationsGL.hecke_det_complexInclusion]
  simp only [Cusp.inf]
  split_ifs with hr hc
  · obtain ⟨e, t, x, hx⟩ := AutomorphicRepresentationsGL.char_real _ (ω.re_cont ⟨_, hr⟩)
    have P := LocalCoefficients.Det.parR_pos ((Units.coeHom ℂ).comp (ω.re ⟨_, hr⟩)) (fun φ m z g => by
      rw [AutomorphicRepresentationsGL.Loc.jR_scalar_eq_scA_detA, AutomorphicRepresentationsGL.Loc.mul_adelicScalar_comm, h φ m]
      rw [LocalCoefficients.Det.dR1]; rfl) ((((LocalCoefficients.locInf k n π).1 ⟨_, hr⟩).1 _).2 rfl)
    rw [ω.parR_cusp LocalCoefficients.locInf _ e t x hx]
    have : ((x : ℂ) + t * Complex.I) = (pz (restrictRealParameterToComplex (π.parR ⟨_, hr⟩))).sum := exp_eq fun r => by
      rw [← P r]
      show _ = (ω.re _ _ : ℂ)
      rw [hx, chR, sign_pos (by simpa using Real.exp_pos r), Units.val_mk0, abs_of_pos (Real.exp_pos r),
        Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
      simp
    simp [pz, restrictRealParameterToComplex, this]
  · rw [co, holomorphicExponents_sum]; simp [pz]
  · rw [co, antiholomorphicExponents_sum]; simp [antiholomorphicExponents]
theorem inf_one (τ : k →+* ℂ) : (Hecke.one k).cusp.inf τ = {0} := by
  have co : ∀ w : CP k, (Hecke.one k).cusp.parC w = {(0, 0)} := fun w =>
    (Hecke.one k).complexParam_cusp_eq LocalCoefficients.locInf w _ _ fun z => by simp [chC, Hecke.co, Hecke.one]
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [AutomorphicRepresentationsGL.parR_one LocalCoefficients.locInf]; simp [pz, restrictRealParameterToComplex]
  · rw [co]; simp [pz]
  · rw [co]; simp [antiholomorphicExponents]
end CyclicBaseChange.A.UnitaryCuspFormDual
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open UnitaryCuspFormDual
theorem dual_cusp_form_properties : Dua := by
  intro k _
  have G : BaseChangeAndInduction.Glob := AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds
  have E : BaseChangeAndInduction.LocalExponentBounds := AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨n, π⟩, hn, u⟩
    have hn' : 0 < n := hn
    refine ⟨⟨⟨n, π.dual⟩, hn, RankinSelbergTheory.EqualRankIntegral.dual_unit u⟩, rfl, fun v => ⟨⟨fun s => ?_, fun s => (BaseChangeAndInduction.UnitarityOfLifts.sat_dual G E π hn u v s).1⟩,
      fun s => (BaseChangeAndInduction.UnitarityOfLifts.sat_dual G E π hn u v s).2⟩, fun τ => inf_dual π τ⟩
    have := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual G E π.dual hn (RankinSelbergTheory.EqualRankIntegral.dual_unit u) v s).1
    rwa [π.dual_dual] at this
  · rintro ⟨⟨n, π⟩, hn, u⟩
    obtain ⟨ω, c⟩ := π.exists_cc
    exact ⟨⟨⟨1, ω.cusp⟩, one_pos, cc_unit c u⟩, rfl, fun v s => sph_cc G hn c v s, fun τ => inf_cc c τ⟩
  · exact ⟨fun v => AutomorphicTensorProduct.one_sat G v, fun τ => inf_one τ, rfl⟩
  · rintro ⟨⟨n, π⟩, hn, u⟩ h
    obtain rfl : n = 1 := h
    obtain ⟨χ, c⟩ := π.exists_cc
    obtain rfl : π = χ.cusp := Subtype.ext c.isChar
    refine ⟨χ, χ.unitary_iff.1 u, ?_⟩
    filter_upwards [(G k 1 χ.cusp (Classical.arbitrary _) one_pos).2.2.2.2.2.2.2.2.2.2.2.2] with v s
    exact sat_char G χ v s
  · rintro ⟨⟨n, π⟩, hn, u⟩ χ hχ
    have T := (G k n π (Classical.arbitrary _) hn).2.2.2.2.2.2.2.1 χ
    refine ⟨⟨⟨n, π.tw χ⟩, hn, T.2 hχ u⟩, rfl, ?_⟩
    filter_upwards [(G k n π (Classical.arbitrary _) hn).2.2.2.2.2.2.2.2.2.2.2.2,
      (G k n (π.tw χ) (Classical.arbitrary _) hn).2.2.2.2.2.2.2.2.2.2.2.2] with v s s'
    refine (BaseChangeAndInduction.SupportCharacterSeparation.sat_tw G π hn χ s s').trans (Multiset.map_congr rfl fun a _ => mul_comm _ _)
end CyclicBaseChange.A
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SolubleArtinAutomorphy
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {F : Fld} [NumberField F] {n : ℕ}

theorem inf_n {M : Fld} [NumberField M] (j : ℕ) (φ : M →+* ℂ) :
    isobaricInfinitesimalCharacter (j • CMBaseChange.heckeCharIsobaric (Hecke.one M)) φ = Multiset.replicate j 0 := by
  induction j with
  | zero => simp [isobaricInfinitesimalCharacter]
  | succ j ih =>
    rw [succ_nsmul, Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
    have e : isobaricInfinitesimalCharacter (CMBaseChange.heckeCharIsobaric (Hecke.one M)) φ = {0} := by
      simp only [isobaricInfinitesimalCharacter, CMBaseChange.heckeCharIsobaric, Multiset.singleton_bind]
      exact CyclicBaseChange.A.UnitaryCuspFormDual.inf_one φ
    rw [← ih, ← e]
    exact Multiset.add_bind _ _ _

theorem matchesAlmostEverywhere_nsmul_trivial (hA : MtA) {M : Fld} [NumberField M] {A : Isob M} {θ : G → ℂ} (m : MatchesAlmostEverywhere₂ A θ) (j : ℕ) :
    MatchesAlmostEverywhere₂ (j • CMBaseChange.heckeCharIsobaric (Hecke.one M)) (j • subgroupExtendByZero₃ fun g : Gal M => (((1 : Gal M →* ℂˣ) g : ℂˣ) : ℂ)) := by
  have o : MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric (Hecke.one M)) (subgroupExtendByZero₃ fun g : Gal M => (((1 : Gal M →* ℂˣ) g : ℂˣ) : ℂ)) :=
    ((hA M A A _ 0 m).2.2.2.2.2.2.2.2.1 1 (Hecke.one M) ClassFieldsTheory.D.hasFiniteLevel_one₂ (fun a => by
      rw [ClassFieldsTheory.D.hecke_one]; rfl)).2.1
  induction j with
  | zero => simpa using matchesAlmostEverywhere_zero₂
  | succ j ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (hA M _ _ _ _ ih).2.2.2.1 o

theorem infinitesimalChar_eq_replicate_zero_of_solvable (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (ρ : Gal F →* Mat n ℂ) (A : Isob F) (fl : HasFiniteLevel₅ ρ)
    (m : MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)) (ad : Adm F) (sol : Sol ρ) (φ : F →+* ℂ) : isobaricInfinitesimalCharacter A φ = Multiset.replicate n 0 := by
  obtain ⟨M, le, fd, e⟩ := ker_fld ρ fl
  have nM : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := fd }
  obtain ⟨k, tw⟩ := hT.2.1 F M inferInstance (sol_step le fd e sol)
  obtain ⟨A', -, hu, ex⟩ := hBt k F M le ad tw A
  obtain ⟨uA', -, hi⟩ := hu m.1
  have wbc : WBC le A A' :=
    ((BaseChangeAndInduction.ev_ov' (h := le)).2 ((AutomorphicTensorProduct.sph_ev I A).mono fun v s w hw => hw ▸ s)).mono fun w s => (ex w s).2
  have m' := ((hB F M le A A' (WeilDeligneTheory.ch ρ)).1 m uA').1 wbc
  have mn := (hA M _ 0 _ (WeilDeligneTheory.ch ρ) (matchesAlmostEverywhere_nsmul_trivial hA m' n)).1 fun g hg => by
    have gF : g ∈ Gal F := Gal_anti le hg
    have k1 : (⟨g, gF⟩ : Gal F) ∈ ρ.ker := by rw [← e]; exact hg
    have k2 : ρ ⟨g, gF⟩ = 1 := k1
    rw [show WeilDeligneTheory.ch ρ g = _ from e0 _ (⟨g, gF⟩ : Gal F), k2]
    simp only [Pi.smul_apply, show subgroupExtendByZero₃ (fun g : Gal M => (((1 : Gal M →* ℂˣ) g : ℂˣ) : ℂ)) g = _ from e0 _ (⟨g, hg⟩ : Gal M)]
    simp
  have eA : A' = n • CMBaseChange.heckeCharIsobaric (Hecke.one M) := (hA M A' _ _ 0 m').2.2.1 mn
  obtain ⟨φ', rfl⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb le φ
  rw [← hi, eA, inf_n]

theorem infinitesimalChar_zero (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hr : TotallyRealFunctoriality.ReRes) : ArtinInfinityTypeOfMatching := by
  intro F _ n ρ A fl m h φ
  rcases h with ⟨ad, sol⟩ | ⟨tr, r⟩
  · exact infinitesimalChar_eq_replicate_zero_of_solvable I hBt hT hA hB ρ A fl m ad sol φ
  obtain ⟨N, nN, kN, sN, cN⟩ := r
  obtain ⟨L₀, _, le, tL, gL, rfl⟩ := rad_fld tr ρ fl N kN cN
  obtain ⟨A', uA', wA⟩ := hb F L₀ le (.inl tr) (.inl tL) A m.1
  have m' := ((hB F L₀ le A A' (WeilDeligneTheory.ch ρ)).1 m uA').1 wA
  have fl' : HasFiniteLevel₅ (ρ.comp (inc le)) := by
    obtain ⟨L, fL, hL⟩ := fl
    exact ⟨L, fL, fun g hg => hL _ hg⟩
  have m2 : MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch (ρ.comp (inc le))) := (hA L₀ A' A' _ _ m').1 fun g hg => by
    rw [show WeilDeligneTheory.ch (ρ.comp (inc le)) g = _ from e0 _ (⟨g, hg⟩ : Gal L₀),
      show WeilDeligneTheory.ch ρ g = _ from e0 _ (⟨g, Gal_anti le hg⟩ : Gal F)]
    rfl
  have ss : SolStep L₀ L₀ := ⟨le_rfl, inferInstance, by
    show ∃ _ : (RelativeGaloisSubgroup L₀ L₀).Normal, Group.IsSolvable (Gal L₀ ⧸ RelativeGaloisSubgroup L₀ L₀)
    rw [show RelativeGaloisSubgroup L₀ L₀ = ⊤ from Subgroup.subgroupOf_self _]
    have : Subsingleton (Gal L₀ ⧸ (⊤ : Subgroup (Gal L₀))) := QuotientGroup.subsingleton_quotient_top
    exact ⟨inferInstance, inferInstance⟩⟩
  have sol' : Sol (ρ.comp (inc le)) := sol_K le le_rfl ss ρ kN sN
  obtain ⟨φ', rfl⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb le φ
  have r1 : (InfinitePlace.mk (φ'.comp (incl le))).IsReal := IsTotallyReal.isReal _
  have r2 : (InfinitePlace.mk φ').IsReal := IsTotallyReal.isReal _
  have := tr
  have e := (hr F L₀ le A A' (.inl tL) m.1 uA' wA).1 ⟨_, r1⟩ ⟨_, r2⟩ (by
    show (InfinitePlace.mk φ').comap (incl le) = InfinitePlace.mk (φ'.comp (incl le))
    exact InfinitePlace.comap_mk _ _)
  rw [CyclicBaseChange.BaseChangeInfinitePlaces.infinitesimalChar_eq_of_isReal A _ r1, ← e, ← CyclicBaseChange.BaseChangeInfinitePlaces.infinitesimalChar_eq_of_isReal A' _ r2]
  exact infinitesimalChar_eq_replicate_zero_of_solvable I hBt hT hA hB _ A' fl' m2 ((hT.2.2.2.2.2.1 L₀).1 (.inl tL)) sol' φ'
end SolubleTowers.SolubleArtinAutomorphy
end
end
section
open NumberField Filter
noncomputable section
namespace SolubleTowers
theorem strongArtinTotallyComplex_of (hP : SolubleStepInductionAllDegrees) (hV : VAg) (hA : MtA) : StrongArtinTotallyComplex := SolubleArtinAutomorphy.strongArtinTotallyComplex_of_induction hP hV hA
theorem strongArtinTower_of (I : AutomorphicTensorProduct.In) (hC : StrongArtinTotallyComplex) (hQ : SplitImaginaryQuadraticExists₂) (hAC : CyclicInductionAndBaseChange) (hN : NonUnitaryIsobaricCyclicTransfer) (hCm : Cmp) (hT : TwF) (hA : MtA) (hB : MtB)
    (hU : ExU) (hE : MtE) (hG : Eig) (hR : ArtinReciprocityForCharacters) (hV : VAg) : StrongArtinTower := SolubleArtinAutomorphy.strongArtinTower_of_hypotheses I hC hQ hAC hN hCm hT hA hB hU hE hG hR hV
theorem strongArtinTotallyReal_of_weakInduction (hT : StrongArtinTower) (hBr : BrauerInductionGalois) (hw : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : MtB) (hV : VAg) (h1 : VirtualIrreducibleCuspidal) : StrongArtinSolubleTotallyReal :=
  SolubleArtinAutomorphy.strongArtinTotallyReal_of_tower hT hBr hw hB hV h1
theorem infinitesimalChar_zero_of_baseChange (I : AutomorphicTensorProduct.In) (hBt : BCt) (hT : TwF) (hA : MtA) (hB : MtB) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (hr : TotallyRealFunctoriality.ReRes) : ArtinInfinityTypeOfMatching :=
  SolubleArtinAutomorphy.infinitesimalChar_zero I hBt hT hA hB hb hr
end SolubleTowers
end
end
