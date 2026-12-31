import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main
import AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.Main
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.LinearAlgebra.CompoundMatrices.TriangularEigenvalues
import AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.NilpotentPPart
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.Curves.Chebotarev.Main

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

section CurveRealizationSteps

variable (p l n g : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def FrG : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
    ∃ al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
    ∃ ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S),
      twFrob (p ^ d) ph ∧ KeepsS l S ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ MarkingIntertwinesConj π.ker l S ph al e

def AllGeneraHypotheses (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] (S₀ : Set (ValuationSubring K)) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ B.IsFunField ka K ∧ Continuous π ∧ Function.Surjective π ∧
  S₀.Finite ∧ InertiaInnerOutside π S₀ ∧ (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL ∧ FrG p l n g π c PL

def AllElementsConstant (D : HE.Datum K) : Prop := ∀ x : D.Om, x ∈ HE.algebraicConstants p D

end CurveRealizationSteps

end HR
end G
end PadicSections
