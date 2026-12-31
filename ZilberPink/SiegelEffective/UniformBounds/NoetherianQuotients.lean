import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
import ZilberPink.SiegelEffective.OptimalSubvarieties.NoetherianQuotients
set_option autoImplicit false

namespace SiegelZilberPink.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem exists_subvariety_quotient (n1 : N1) (hno : Noeth X 𝓕) {Spc Spc' : Set A → Prop}
    (h : ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ))
    (hfin : ∀ W, Closed X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed X 𝓕 (a γ '' W))
    (hcl' : ∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W) (hspc : ∀ S, Spc S → ∀ γ ∈ Γ, Spc (a γ '' S))
    (hspc' : ∀ S', Spc' S' ↔ ∃ S, Spc S ∧ S' = sat a Γ S) (hs : Sound0 X 𝓕 Spc) {W' V : Set A}
    (hW' : Subvariety X 𝓕' W') (hV : Closed X 𝓕 V ∨ V = W') (hsub : W' ⊆ sat a Γ V) : ∃ W, Subvariety X 𝓕 W ∧ W ⊆ V ∧
      sat a Γ W = W' ∧ dim X 𝓕 W = dim X 𝓕' W' ∧ defect X 𝓕 Spc W = defect X 𝓕' Spc' W' := by
  obtain ⟨W, h1, h2, rfl⟩ := SiegelEffective.NoetherianQuotients.exists_sat_eq_of_subset hcl' n1 hno h hfin hW'
    (hV.elim id fun e => e ▸ ((hcl' _).1 hW'.1).1) hsub
  exact ⟨W, h1, h2, rfl, (SiegelEffective.NoetherianQuotients.dim_sat hcl' n1 hno h hfin h1).symm, (SiegelEffective.NoetherianQuotients.defect_sat hcl' n1 hno h hfin hspc hspc' hs h1).symm⟩

end SiegelZilberPink.F
