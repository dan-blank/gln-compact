import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Values

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Small)
open Divisor (deg volume)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type}

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) (V : ValuedPow 𝒰 1 K) [IsScaled V] (v : Λ) {D E : Divisor n} {d : ℕ} {e x y : I → Bop K}

abbrev space (D) := ((Z.jets v D).magnusAuxiliaryRingMap V (Z.jets v D) 1).range
end Stages
end SteinbergForms.Filling
