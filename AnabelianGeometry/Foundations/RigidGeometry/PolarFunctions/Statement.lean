import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.PointDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def DivisorEqOfDegreeZero : Prop := ∀ (B L : Type) [Field B] [IsAlgClosed B] [Field L] [Algebra B L], IsFunField B L →
  ∀ (f : L) (D : HDiv B L), f ≠ 0 → HDiv.deg D = 0 →
    (∀ (W : HPlace B L) (t : L), IsUnif W t → W.1.valuation f ≤ W.1.valuation t ^ D W) → IsPrincipalDivisorOf f D
end PadicSections.G.LocalCurveModels
