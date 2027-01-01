import Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.SphericalHeckePolynomial
import Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DerivedPatching.U
namespace UnramifiedLiftingTheorem
theorem lifting_input_trivial {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)}
    {π' : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {R : Rep 2 (Ol l)} (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (tg : ModularityOverCMFields.IsLiftingTarget F U R) :
    BoundPlaceInput ι B U π' R fun _ _ => True :=
  ⟨fun D ϖ Y u j und hϖ a b c hr _ e => ho l F ι B U D ϖ Y (red R) u j bs lv und hϖ a b c
    (fun g hg => ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (tg.det g hg)) hr e, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
end UnramifiedLiftingTheorem
open UnramifiedLiftingTheorem

end DerivedPatching.U

namespace DerivedPatching
theorem A.lift0M (hS : PGLTwoSystemExists) (hi : A2i) (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (h2 : LocalGlobalTorsionTheorem) (hO : B.OccurrenceTorsionToComplex) (hE : B.EigenvaluesAreAlgebraicIntegers) (hSu : A.LiftingSetupExists) (hC : A.Core) :
    ModularityOverCMFields.Lift := by
  obtain ⟨C₁, h2⟩ := h2
  obtain ⟨C₂, hC⟩ := hC
  refine ⟨C₁ + C₂ + 11, ?_⟩
  intro l _ F _ ι B U π' R bs lrg lv tg lev cg
  have l1 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₁ ≤ _) lrg
  have l2 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₂ ≤ _) lrg
  have l11 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 11 ≤ _) lrg
  have l5 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 5 ≤ _) lrg
  refine DerivedPatching.U.UnramifiedLiftingTheorem.core bs lv tg lev cg hS hi _ (DerivedPatching.U.UnramifiedLiftingTheorem.lifting_input_trivial ho bs lv tg) (fun D und => ?_)
    (fun E D ϖ Y Y' a u j f c => hO l E ι F D _ ϖ Y Y' a u j f bs l5 c)
    (fun D ϖ Y' u j hϖ e => hE l ι F D _ ϖ Y' u j bs l5 hϖ e) (fun D ϖ E₁ und hϖ fs => ?_)
  · obtain ⟨δ, E₀, f₀, t₀⟩ := h2 l F B U D R bs l1 lv und tg
    exact ⟨δ, E₀, f₀, fun E h f o q N m Q cU c ϖ a Y ok tm ch pr => t₀ E q N m Q cU c ϖ a Y h f o ok tm ch pr⟩
  · obtain ⟨E, T, τ, ζ, cU, a₀, hle, su⟩ := hSu l F B U D R E₁ ϖ bs l11 lv und tg hϖ fs
    exact ⟨E, T, a₀, hle, su.residualCondition, su.trc, fun δ Y₀ u₀ u t => hC l E F B U D T R τ ζ cU ϖ a₀ δ Y₀ u₀ u l2 su t⟩
end DerivedPatching
