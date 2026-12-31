import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.RegularSubspace
import AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace TensorMulRiemannRoch

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mem_LSp_of_div (C : Cv K Ω) {u : C.F} {E : C.Dv} (hu : B.IsDivOf Ω C.F u E) : u ∈ B.LSp (-E) :=
  Submodule.subset_span fun V τ hτ => by
    rw [hu V τ hτ, Finsupp.neg_apply, neg_neg]

end TensorMulRiemannRoch

end PadicSections.G.Mv
