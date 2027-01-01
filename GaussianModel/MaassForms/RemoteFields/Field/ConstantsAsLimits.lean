import GaussianModel.MaassForms.RemoteFields.Field.Basic

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {I ι κ : Type} [Finite ι] [Finite κ] {𝒱 : Ultrafilter I} {x : I → PrimePlace L}
  {B C : ℕ → L.Sub ι}

namespace IsLow

theorem of_le {u : ℕ → ℝ} (b : ∀ n, Bdl (B n)) (l : ∀ n, ht (B n) ≤ u n) (t : Tendsto (fun i => u (win (x i))) 𝒱 (𝓝 0)) : IsLow 𝒱 x B :=
  ⟨b, squeeze_zero (fun _ => ht_nonneg (b _)) (fun _ => l _) t⟩

variable (b : IsLow 𝒱 x B)
include b

protected theorem map (f : Mat ι κ) : IsLow 𝒱 x fun n => (B n).map f := of_le (fun n => Bdl.map (b.bdl n)) (fun n => ht_map_le f (b.bdl n)) b.tendsto

theorem mem : low 𝒱 x (ulim 𝒱 fun i => B (win (x i))) := SubField.sInf_apply.2 fun _ h => h _ _ b

end IsLow

variable (w : Tendsto (fun i => win (x i)) 𝒱 atTop)
include w

end Maass.Remote
