import GaussianModel.MaassForms.RemoteFields.Defs
import GaussianModel.MaassForms.RichFields.PointCalculus
import GaussianModel.Foundations.Statement.Nullstellensatz.MeanField
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.Foundations.Integers.Interpolation.CrossingRuleLimit

noncomputable section
namespace Maass.Remote.DivisorConstruction
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Nullstellensatz Filter Topology MeasureTheory Set
variable {L Ω : Lin} [World L] [Tensor Ω] {α β : Type}

structure Windows (Θ : Theta L) where
  𝒰 : Ultrafilter ℕ
  L₁ : Lin
  [world : World L₁]
  [sheaves : Sheaves L₁]
  [places : Places L₁]
  Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁
  ext : GaussianFoundations.Ext L L₁
  diag {ι : Type} [Finite ι] (X : L.Sub ι) : Λ.To (fun _ => X) (ext X)
  t : ℕ → ℝ
  tendsto : Tendsto t atTop atTop
  J : L₁.Div
  term (n) : Λ.term n J = Interpolation.windowDiv Θ.primes 1 (t n)

attribute [instance] Windows.world Windows.sheaves Windows.places

namespace Windows
variable {Θ : Theta L} (W : Windows Θ)

abbrev k : Lin := (constants W.L₁).lin

def law : Measure W.L₁.Place := volume.withDensity fun v => .ofReal (order W.J v)

def typeAt (v : W.L₁.Place) : TermValueList (SumIndex (ElementIndices L) (ElementIndices W.k)) :=
  Family.type fun n a => val v ((Family.ofEmb W.ext.toEmb).join (.ofEmb (constants W.L₁).incl.toEmb) n a)

def support : Set (TermValueList (SumIndex (ElementIndices L) (ElementIndices W.k))) := {τ | ∀ U ∈ 𝓝 τ, ∃ᵐ v ∂W.law, W.typeAt v ∈ U}

end Windows

end Maass.Remote.DivisorConstruction
