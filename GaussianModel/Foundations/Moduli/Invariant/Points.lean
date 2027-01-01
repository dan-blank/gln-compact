import GaussianModel.Foundations.Moduli.Invariant.Defs
import GaussianModel.Foundations.Moduli.Integers.CurvesMeet
import GaussianModel.Foundations.Nullstellensatz.Shadow.Limit

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Tripod
open Nullstellensatz (SitedUltraproduct)
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {c : SmoothCurve L} {α β ι I : Type} [Finite α] [Finite β] [Finite ι]
  {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] {ε : ℝ}

abbrev InvariantExpression.value (r : InvariantExpression L ι) (x : c.Valued Ω) : InvariantExpression Ω ι := ⟨r.p, x r.rel, r.S, r.countable⟩

end GaussianFoundations.Moduli
