import GaussianModel.MaassForms.Classes.Hull.Boxes
import GaussianModel.MaassForms.Classes.FixedSystems.Degree
import GaussianModel.MaassForms.Variety.RiemannRoch.GrowthBound
import GaussianModel.MaassForms.Variety.Cut.Main

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

namespace Products
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓥 : Products Ω ι} {X Y E : ∀ n, Sys (Ω n)}
  {a b : ι → ℝ} {Λ Λ' t : ℝ}

theorem Linear.mul (x : 𝓥.Linear X) (y : 𝓥.Linear Y) : 𝓥.Linear (X * Y) :=
  let ⟨s, h⟩ := x.bounded; let ⟨t, k⟩ := y.bounded
  ⟨x.rational.mul y.rational, s + t, (h.and k).mono fun _ h => by simp only [add_mul]; exact h.1.mul h.2⟩

variable [Nonempty ι]

end Products

namespace Product
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] {V : Product Ω ι} {X : Sys Ω} {a : ι → ℝ} {Λ : ℝ}

@[simp] theorem family_hullAt (X : Sys Ω) (a Λ) : V.family.hullAt (fun _ => X) a Λ = V.hull X a Λ := by simp [Varieties.hullAt]

variable [Nonempty ι]

end Product
end Maass
