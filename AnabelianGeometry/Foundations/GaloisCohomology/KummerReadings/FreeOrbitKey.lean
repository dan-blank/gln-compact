import Mathlib

namespace PadicSections
namespace G

theorem key_hom_eq_of_sup_eq_top {G' B : Type} [Group G'] [Group B] (f₁ f₂ : G' →* B) (V Nm : Subgroup G')
    (hV : ∀ v ∈ V, f₁ v = f₂ v) (hN : ∀ t ∈ Nm, f₁ t = f₂ t) (hs : Nm ⊔ V = ⊤) : f₁ = f₂ := by
  have hle : Nm ⊔ V ≤ MonoidHom.eqLocus f₁ f₂ := sup_le (fun t ht => hN t ht) (fun v hv => hV v hv)
  ext g
  exact hle (hs ▸ Subgroup.mem_top g)

end G
end PadicSections
