import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DescentStatement
import Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.BrauerFrobeniusData
open PolarisedDeformation AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)

section
variable {F K : Fld} [NumberField F] [NumberField K]

variable (pl : AutomorphicTensorProduct.Places) (sf : AutomorphicTensorProduct.SplitF)

theorem conjPlace_conjPlace_of_isCMField [IsCMField K] (sf : AutomorphicTensorProduct.SplitF) (v : AutomorphicTensorProduct.Pl K) : cv (cv v) = v :=
  ((sf K K K le_rfl le_rfl).2.2.2.2.1 v).1

end

section
variable {F : Fld} [NumberField F] {n : ℕ}

theorem satake_complexConj_eq_satake_dual [IsCMField F] (sf : AutomorphicTensorProduct.SplitF) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) {ρ : Cusp F (Fin n)} (uρ : ρ.Unitary)
    {v : AutomorphicTensorProduct.Pl F} (hs : (ρ.loc v).Sph) (hs' : (ρ.loc (cv v)).Sph)
    (e : sat (ρ.loc (cv v)) = (sat (ρ.loc v)).map (·⁻¹)) :
    sat ((ρ.cj (IsCMField.complexConj F).toRingEquiv).loc v) = sat (ρ.dual.loc v) := by
  have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual gl ex ρ hn uρ v hs).2
  have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below gl ex ρ hn uρ (IsCMField.complexConj F).toRingEquiv (cv v) hs').2
  have e0 : below (IsCMField.complexConj F).toRingEquiv.toRingHom (cv v) = v := conjPlace_conjPlace_of_isCMField sf v
  rw [e0] at d2
  rw [d1, d2, e]

end
end DworkFamily.BrauerFrobeniusData
end
end
