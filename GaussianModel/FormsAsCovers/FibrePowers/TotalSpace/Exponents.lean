import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Volumes

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late ev od HasPoints)
open Grand.Volume (Exact)

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {g : J' → J} {Q : ∀ j, (𝓕 j).Ruler} {δ : ℝ}

structure Exponents (Q : ∀ j, (𝓕 j).Ruler) where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  [finite : Module.Finite ℚ E]
  f : E →+ ∀ j, (𝓕 j).E
  H : J → Val E → ℝ
  polytope (j) : IsPolytope (H j)
  nonneg (j) : 0 ≤ H j
  absorbs (ψ) : ∃ c > 0, ∀ G : Val E, G ψ ≤ c * (∑ j, H j) G
  push (j) (G : Val _) : H j (G.comp f) = lift j (Q j).Q G

attribute [instance] Exponents.group Exponents.module Exponents.finite

namespace Exponents
variable (𝔅 : Exponents fun b => Q (g b)) (𝔜 : Exponents Q)

abbrev both : 𝔅.E × 𝔜.E →+ ∀ j, (𝓕 j).E := ((expMap 𝓕 g).comp 𝔅.f).coprod 𝔜.f

def part (r w : ℚ) (j : J) (G : Val (𝔅.E × 𝔜.E)) : ℝ := r * 𝔜.H j (G.comp (.inr ..)) + w * ∑ b with g b = j, 𝔅.H b (G.comp (.inl ..))

end Exponents

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Flow k} {E α : Type}

end FormsAsCovers.Powers
