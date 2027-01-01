import ArtinConjecture.GaloisFields.Families.Statements.Defs
import Functoriality.SmallRank.Assembly.BaseChangeAndInduction.Main
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.LocalDivisionAlgebra
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SolubleClosureModels
import ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.EulerFactors
open NumberField Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.SphericalBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem galOver_of (h : k ≤ k') (hg : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; IsGalois k k') : GalOver k k' := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have H := SolubleTowers.ImaginaryQuadraticFields.galOver (F := k) (L := k') k'.val
  have e1 : k'.val.fieldRange = k' := IntermediateField.fieldRange_val k'
  have e2 : (k'.val.comp (algebraMap k k').toRatAlgHom).fieldRange = k := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact a.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  rw [e1, e2] at H
  exact H

theorem cyc (h : k ≤ k') (hg : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; IsGalois k k')
    (hp : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; (Module.finrank k k').Prime) :
    ∃ s σ η, CycExt k k' (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; Module.finrank k k') s σ η :=
  CMBaseChange.cyc_of h hp (galOver_of h hg) (BaseChangeAndInduction.Q.finrank_eq h).symm

end ArtinGaloisProofs.SphericalBaseChange
