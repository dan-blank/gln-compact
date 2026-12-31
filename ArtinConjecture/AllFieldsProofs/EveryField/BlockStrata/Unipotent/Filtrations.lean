import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

structure RadChart (p : ℕ) [Fact p.Prime] {R Δ I A : Type} [CommRing R] [Group Δ] [AddCommGroup A] [Module R A]
    (Ψ : Sys R Δ I A) (W : Type) [AddCommGroup W] [Module R W] where
  g : ℕ
  Y : Type
  Q : Type
  [topY : TopologicalSpace Y]
  [grpQ : AddCommGroup Q]
  [topQ : TopologicalSpace Q]
  e : Q →+ Fin g → ℚ_[p]
  adic : IsAdic p e
  nil : IsNilpotent (p : R)
  comm : ∀ a b : Δ, a * b = b * a
  div : Function.Bijective fun γ : Δ => γ ^ p
  ev : A →ₗ[R] (Y × Q → W)
  𝒮 : List I → Submodule R (Y → W)
  Z : List I → Set Y
  t : Δ → Y → Q
  t_mul : ∀ γ γ' y, t (γ * γ') y = t γ y + t γ' y
  cont_t : ∀ γ, Continuous (t γ)
  dense : ∀ y, DenseRange fun γ : Δ => t γ y
  basis : TopologicalSpace.IsTopologicalBasis {U : Set Y | IsClopen U}
  cut : ∀ s, ∀ f ∈ 𝒮 s, ∀ U, IsClopen U → U.indicator f ∈ 𝒮 s
  compact : ∀ s, ∀ f ∈ 𝒮 s, ∃ C, IsCompact C ∧ Function.support f ⊆ C
  sub : ∀ s, s ≠ [] → (Ψ.sub s).map ev = schwartzTensor Q (𝒮 s)
  null : ∀ s, s ≠ [] → ∀ a ∈ Ψ.sub s, (a ∈ Ψ.null s ↔ ∀ z : Y × Q, z.1 ∈ Z s → ev a z = 0)
  ρ : ∀ (γ : Δ) s, s ≠ [] → ∀ a ∈ Ψ.sub s, ∀ y x, ev (Ψ.ρ γ a) (y, x) = ev a (y, x - t γ y)
  fac : ∀ s s' : List I, List.Forall₂ (fun i j => ∃ γ : Δ, Ψ.act γ i = j) s s' → Ψ.sub s = Ψ.sub s' ∧ Ψ.null s = Ψ.null s'

attribute [instance] RadChart.topY RadChart.grpQ RadChart.topQ

end ArtinAllFieldsProofs.StrataBlockAnnihilation
