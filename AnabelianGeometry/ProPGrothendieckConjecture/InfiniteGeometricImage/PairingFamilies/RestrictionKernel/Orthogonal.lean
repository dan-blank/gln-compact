import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module Submodule Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ}
def k0B {C : Type} [CommRing C] (K : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) C) (x : Fin h ⊕ Fin h → V) : (V → C) →ₗ[C] (V → C) →ₗ[C] C :=
  ∑ i, ∑ j, K i j • (LinearMap.mul C C).compl₁₂ (LinearMap.proj (x i) : (V → C) →ₗ[C] C) (LinearMap.proj (x j) : (V → C) →ₗ[C] C)
variable [IsTopologicalGroup V] [IsDomain (Br p V)] {x : Fin h ⊕ Fin h → V} {κ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (Br p V)}
  (z1 : ∀ w, mu (⇑(uc p V) ∘ x - 1) w = 0 → ∃ s ∈ CocycleSectionsAlongFamily (uc p V), s ∘ x = w)
  (z3 : ∀ (Ψ : ContinuousCharacterPoint p V) w, mu (⇑Ψ.1 ∘ x - 1) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles Ψ.1, c ∘ x = w)
  (pr : ∀ Ψ : ContinuousCharacterPoint p V, ∀ s ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), ∀ c ∈ ContinuousTwistedCocycles Ψ.1, (∃ b, IsCupProductPrimitive₂ (invCharacter Ψ.1) Ψ.1 s c b) ↔ k0B (κ.map (vl Ψ)) x s c = 0)
  (rd : ∀ Ψ : ContinuousCharacterPoint p V, pq Ψ.1 (ContinuousTwistedCocycles (invCharacter Ψ.1)) = TwistedCoboundaries Ψ.1 ∧ pq Ψ.1 (TwistedCoboundaries (invCharacter Ψ.1)) = ContinuousTwistedCocycles Ψ.1)
variable (z2 : ∀ Ψ : ContinuousCharacterPoint p V, ∀ c ∈ ContinuousTwistedCocycles Ψ.1, c ∘ x = 0 → c = 0)
  (z2' : ∀ y, ∃ α : Fin h ⊕ Fin h → Br p V, ∑ i, α i * (uc p V (x i)⁻¹ - 1) = uc p V y⁻¹ - 1 ∧ ∀ Ψ : ContinuousCharacterPoint p V, ∀ c ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), c y = ∑ i, vl Ψ (α i) * c (x i))
  (dn : ∀ Ψ : ContinuousCharacterPoint p V, (∀ i, Ψ.1 (x i) = 1) → Ψ.1 = 1)
end ProPGrothendieck.SO.U
