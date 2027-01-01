import Mathlib
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_eq_zero_of_principal (hF : IsFunField ka K) {p : HDiv ka K} (hp : p ∈ Prin ka K) :
    p.deg = 0 := by
  have hn : -p ∈ Prin ka K := neg_mem hp
  obtain ⟨f, hf, hD⟩ := hp
  obtain ⟨f', hf', hD'⟩ := hn
  have h1 := deg_nonpos_of_isDivOf hF hf hD
  have h2 := deg_nonpos_of_isDivOf hF hf' hD'
  have h3 : (-p).deg = -p.deg := (degHom ka K).map_neg p
  omega

end G
end PadicSections
