import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticHeckeCharacter
import Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedTraces
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SplitPlaceInduction
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SymmetricPowers
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.QuadraticExtensionCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL

variable {K : Fld} {y : Qb}

instance fd_adj (y : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)


section
variable {K : Fld} [NumberField K] {ξ : Gal K →* ℂˣ} {η : Hecke K}

theorem unr (hc : Continuous ξ) (ha : IsArt ξ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (hI : ∀ g : Gal K, (g : G) ∈ Ine P → ξ g = 1) : η.Unr (PolarisedDeformation.pt K P hP).v := by
  intro u hu
  obtain ⟨g, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt K P hP) u
  have e : ‖((weilReciprocityMap (PolarisedDeformation.pt K P hP) g : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K)‖ =
      SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v ^ (-(-deg (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P g)) := by
    rw [neg_neg]; exact SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt K P hP) g)
  have d0 : deg (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P g = 0 := by
    rw [neg_neg] at e
    have e' : SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v ^ deg (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P g = 1 := e.symm.trans hu
    have q1 := SymplecticTransfer.one_lt_residueCard₇ (PolarisedDeformation.pt K P hP).v
    exact (zpow_eq_one_iff_right₀ (by linarith) q1.ne').1 e'
  have gi : (g : G) ∈ LocalInertiaGroup (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P := (WeilDeligneTheory.weil.ker _ _ g.2).1.1 d0
  have gE : (g : G) ∈ Gal K := (Subgroup.mem_inf.1 gi).2
  rw [PolarisedDeformation.hv.artin_local_reciprocity_apply hc ha hP g gE]
  exact hI ⟨g, gE⟩ (Subgroup.mem_inf.1 gi).1

theorem sph_tw {n : ℕ} {π : Cusp K (Fin n)} {v : AutomorphicTensorProduct.Pl K} (hχ : η.Unr v) (h : (π.loc v).Sph) :
    ((π.tw η).loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds K n (π.tw η) v).2.2.1 _ ((LocalCoefficients.locF_holds K n π v).2.2.2.1 η)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show (((((η.loc v).comp Matrix.GeneralLinearGroup.det) κ : _) : ℂ) • (π.loc v).π κ) y = y
  have d : ‖((Matrix.GeneralLinearGroup.det κ : (AdelicSymplecticBasics.Fv K v)ˣ) : AdelicSymplecticBasics.Fv K v)‖ = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hκ).2
  have d' : η.loc v (Matrix.GeneralLinearGroup.det κ) = 1 := hχ _ d
  rw [MonoidHom.comp_apply, d', Units.val_one]; simpa using b κ hκ

end

end TotallyRealModularity.QuadraticExtensionCharacter

namespace TotallyRealModularity.QuadraticExtensionCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {F K : Fld} [NumberField F] [NumberField K]

theorem bcw (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) {h : F ≤ K} {A : Isob F} {A' : Isob K} (e : TotallyRealFunctoriality.IsWeilRestriction A A') {v : AutomorphicTensorProduct.Pl F}
    {w : AutomorphicTensorProduct.Pl K} (m : w ∈ BaseChangeAndInduction.ov h v) : LocalLanglandsCorrespondence.CharacterInduction.BCw A A' v w := by
  have o := LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator m
  have t' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F (ptV K w).P (ptV K w).max) A = LocalLanglandsCorrespondence.wI o.mid A := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point o.mid A
  have r : LocalLanglandsCorrespondence.wI (ptV K w) A' = restrictConjCharacter (ptV K w).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F (ptV K w).P (ptV K w).max) A) :=
    (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K w) A').symm.trans (e (ptV K w).P (ptV K w).max)
  rw [t', LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.wI_mid_eq_resC S T o A, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.res_comp o] at r
  exact r

theorem ex_down (I : AutomorphicTensorProduct.In) {h : F ≤ K} {A : Isob F} {A' : Isob K} {v : AutomorphicTensorProduct.Pl F} {x : AutomorphicTensorProduct.Pl K} {e}
    (he : IsSplitCompletionIso (incl h) v x e) (hx : IsExactAtSplitPlaces h A A') (uA' : AutomorphicTensorProduct.Unit A') (s : SphI A' x) :
    SphI A v ∧ satI A v = satI A' x := by
  obtain ⟨Y, y1, y2⟩ := TotallyRealFunctoriality.exists_unramified_exponents_lt_half I.glob I.exp A' x uA' s
  have e1 : isobaricSupport A v = Y.map fun z => ch (nu (ptV F v) z) := by
    refine Multiset.map_injective (pull_inj e.symm) ?_
    rw [← hx v x e he, y2, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => (BaseChangeAndInduction.SplitPlaceTransport.pull_nu he z).symm
  obtain ⟨a, b⟩ := BaseChangeAndInduction.TwistActionPoleCount.sph_of I.glob v Y y1 e1
  obtain ⟨-, d⟩ := BaseChangeAndInduction.TwistActionPoleCount.sph_of I.glob x Y y1 y2
  have q : SymplecticTransfer.qv x = SymplecticTransfer.qv v := by rw [qv_eq_qv_placeUnder_pow_residueDegree h x, BaseChangeAndInduction.SplitPlaceTransport.residueDegree_eq_one_of_localIso he, pow_one, placeUnder_eq_of_splE he]
  rw [q] at d
  exact ⟨a, b.trans d.symm⟩

theorem exs (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X : TotallyRealFunctoriality.X2) : ExS := by
  intro k K _ _ h A A' tk tK uA uA' W P hP hl s
  have res := (X k K h tk tK A A' uA uA').1 W
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨S, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have ex : IsExactAtSplitPlaces h A A' := CMBaseChange.exact_baseChange_of_restriction hy T fun v w m => bcw S T res m
  obtain ⟨e, he⟩ := SplitPlaceGoodReduction.exists_completion_equiv_of_split h hP hl
  exact ex_down I he ex uA' s
end TotallyRealModularity.QuadraticExtensionCharacter
