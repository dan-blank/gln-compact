import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole
import Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.PrescribedNorm
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing

open NumberField IsDedekindDomain AutomorphicRepresentationsGL BaseChangeAndInduction.QuadraticCharacterInduction
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {F₀ F k K : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F]
variable [Field k] [NumberField k] [Field K] [NumberField K]
variable [Algebra F₀ F] [Algebra F₀ k] [Algebra F K] [Algebra k K]

theorem inc_two {M L : Type} [Field M] [NumberField M] [Field L] [NumberField L] [Algebra M L] [IsGalois M L]
    {g : L ≃ₐ[M] L} (hg : ∀ x, x ∈ Subgroup.zpowers g) (h2 : g * g = 1) (h1 : g ≠ 1) (x : IdeleGroup₃ L) :
    iI M L (nmI M x) = x * cjI g.toRingEquiv x := by
  rw [NonSolubleDescent.CoboundaryLemmas.ideleIncl_norm_eq_prod_conj hg, orderOf_eq_prime (p := 2) (by rw [pow_two, h2]) h1]
  simp [Finset.prod_range_succ]

end ArtinGaloisProofs.CharacterNormComposite
