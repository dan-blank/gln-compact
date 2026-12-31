import GaussianModel.RankTwo.BaseChange.GroundField
import GaussianModel.RankTwo.TameSystems.Defs
import GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity
import GaussianModel.MaassForms.Variety.RiemannRoch.CutDegree
import GaussianModel.MaassForms.Variety.RiemannRoch.GrowthBound
import GaussianModel.MaassForms.Variety.Roof.Basic
import GaussianModel.MaassForms.Variety.Roof.Main

noncomputable section

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (𝓕 : Varieties Ω (Fin 2))

structure Full (X : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational X
  pos : 0 < 𝓕.vol (𝓕.cls X)
  hull {Λ : ℝ} : 0 ≤ Λ → 𝓕.hull X Λ = min (𝓕.vol (𝓕.cls X)) Λ

end

variable {Ω : Lin} [Tensor Ω]

def Sparse (E : SubField Ω) (N A : Ω.Sub Unit) (s ε : ℝ) : Prop := ∀ Y, E Y → A ≤ Y → exc N A - exc N Y ≤ s * exc Y A + ε

end SteinbergRankThree.Descent
