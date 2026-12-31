import Mathlib
import AnabelianGeometry.Foundations.Curves.ChartReadings.FinitePointsStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def FrobeniusSqFixedLiftUnique : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (c c' : b.O), b.r c = b.r c' →
  b.j c ^ l ^ 2 = b.j c → b.j c' ^ l ^ 2 = b.j c' → b.j c = b.j c'
end PadicSections.G.LocalCurveModels
