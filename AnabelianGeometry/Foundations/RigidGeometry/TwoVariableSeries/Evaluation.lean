import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
section PTSp
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {S' : Sv P r'}
def PT_ev (W : DoubleSeries S S') (x : W.K) (j : Fin (r + 1)) (z : ℂ_[l]) : S'.K := S'.C.of fun j' n => S.C.ev (W.C.co x j' n) j z
variable {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
end PTSp
end PadicSections.G.LocalCurveModels
