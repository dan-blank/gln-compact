import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def SemilinearAutPreservesPicSubgroup : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (s : ConstantPreservingAut₃ Ω F), (∀ c, ∃ c', s.σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) → s.σ M.t = M.t →
  ∀ x ∈ M.SameDiscClasses, Pic.push s x ∈ M.SameDiscClasses

end PadicSections.G.LocalCurveModels
