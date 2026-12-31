import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r r' : ℕ} {Ω κ F' : Type} [Field Ω] [Field κ] [Field F'] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r' (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
def IsPlaceInDisc (X' : ModelInDiscsAtInfinity M' τ' C) (P : HPlace Ω F') : Prop := ∃ j z, ‖b.j z‖ < 1 ∧ P = X'.Q j z
end
end PadicSections.G.LocalCurveModels.Q
