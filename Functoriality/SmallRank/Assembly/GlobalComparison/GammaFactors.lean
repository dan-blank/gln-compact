import Functoriality.SmallRank.Assembly.GlobalComparison.ParameterTwists
import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.KFiniteCuspForms
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
import Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.RestrictedProductFunctions
import Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
import Functoriality.SmallRank.PadicGroups.SymplecticModels.CompactOpenIndices
import Functoriality.SmallRank.PadicGroups.SymplecticModels.MirabolicDescent
import Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaIntegration
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.CompactCoefficientsCuspidal
import Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UniquenessOfSolutions
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Convolution
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnfolding
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspFormProjection
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FredholmFiniteness
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentOrbits
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.SatakeBound
import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
import Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.Main
import Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
import Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.FinitePart
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Gl
open SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc AutomorphicComparison
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
theorem whittakerFamily_invariant_smooth_subquotient {𝔣 : Fam n v} (hJ : InJac 𝔣 χ) (z) : IsRightInvariantSpace (𝔣.FamilyWhittakerModel χ z) ∧ (∀ W ∈ 𝔣.FamilyWhittakerModel χ z, FSmooth W) ∧
    ∀ ρ, IsSubquotientRep (𝔣.FamilyWhittakerModel χ z) ρ → IsSubquotientRep (𝔣.InducedFamilySpace z) ρ := by
  obtain ⟨S, s1, s2, -⟩ := exists_whittaker_map_surjective hJ z
  rw [← s1]
  refine ⟨rightInvariant_map (rightInvariant_inducedFamily 𝔣 z) S fun g f _ => s2 g f, ?_, fun ρ ⟨A, a1, a2, a3⟩ => ⟨𝔣.InducedFamilySpace z ⊓ A.comap S, inf_le_left,
    fun g f hf => ⟨rightInvariant_inducedFamily 𝔣 z g f hf.1, show S _ ∈ A from s2 g f ▸ a2 g _ hf.2⟩, a3.comp S ?_ fun g f _ => s2 g f⟩⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact Subgroup.isOpen_mono (H₁ := AutomorphicComparison.stab (rtR _ _) f) (H₂ := AutomorphicComparison.stab (rtR _ ℂ) (S f))
      (fun g (hg : rt g f = f) => show rt g (S f) = S f by rw [← s2, hg]) (smooth_of_mem_inducedFamily 𝔣 z f hf)
  · exact le_antisymm (by rintro _ ⟨f, hf, rfl⟩; exact hf.2) fun W hW =>
      let ⟨f, hf, e⟩ := a1 hW; ⟨f, ⟨hf, show S f ∈ A from e ▸ hW⟩, e⟩
theorem jac (c : Continuous χ) (c1 : χ ≠ 1) (𝔣 : Fam n v) : InJac 𝔣 χ :=
  WhittakerFunctionals.inJac c c1 (GelfandKazhdan.inWhAll F n inIrrAdm casselmanCriterionGL_holds v χ 𝔣 c c1)
end
variable [Fact CharCusp] {R : LLC W0} {K : SymmetricPowerDeduction.TotallyRealSubfield} {n : ℕ} {lam : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K}
end AutomorphicRepresentationsGL.Gl
end
end
