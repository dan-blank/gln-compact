import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.MarkedLines.PlaceReduction
import AnabelianGeometry.Foundations.Curves.Ramification.Index
import AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.FrobeniusPower
import AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.Heights.FunctionFields.OrderInExtension
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

def BaseFieldInclusionAdjoin {K : Type} [Field K] (p : ℕ) (X : Cv K) : X.F →+* AdjoinOverConstants p X ∅ where
  toFun x := ⟨x.1, IntermediateField.subset_adjoin _ _ (Or.inr x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isAlgebraic_adjoinOverConstants_closure {K : Type} [Field K] (p : ℕ) (X : Cv K) :
    Algebra.IsAlgebraic (AdjoinOverConstants p X ∅) (HE.Cl K) := by
  letI : Algebra K (AdjoinOverConstants p X ∅) := ((BaseFieldInclusionAdjoin p X).comp (algebraMap K X.F)).toAlgebra
  haveI : IsScalarTower K (AdjoinOverConstants p X ∅) (HE.Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := K) a).tower_top (AdjoinOverConstants p X ∅)⟩

end

end MarkedLineValuations
end G
end PadicSections
