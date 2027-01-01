import GaussianModel.MaassForms.TwoLegs.Theta.Sections
import GaussianModel.MaassForms.Line.Defs
import GaussianModel.MaassForms.Line.Values.Count
import GaussianModel.MaassForms.Line.Interpolation.Existence

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line Adelic Descent

variable {ℓ : ℕ} [Fact ℓ.Prime] {L k : Lin} [World L] [Tensor k] {δ ε M M' s s' c : ℝ} {μ μ' : Plane ℓ → L.Sub Unit} {R : Set Site}
  {C : Curve k (Shift ℓ) (Plane ℓ)} {emb : SitedFieldEmbedding L k} {O O' : ℝ → Set (Plane ℓ)} {B B' : Set (Plane ℓ)} {α : Profile (Shift ℓ)} {n : ℕ}

def Thin (O : ℝ → Set (Plane ℓ)) (s ε : ℝ) : Set (Profile (Shift ℓ)) := {α | ∀ x, α (shift x) ≠ 0 → x ∈ O ε ∧ α (shift x) ≤ ε * s}

variable {I : Type} [Countable I] (𝒲 : Ultrafilter I) {A A' : I → Plane ℓ → k.Sub Unit}

variable [Complete k] [IsRich k]

end Maass.Legs.Theta
