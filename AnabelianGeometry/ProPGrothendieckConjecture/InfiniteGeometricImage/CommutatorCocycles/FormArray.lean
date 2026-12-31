import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.FormArrayDescent

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U₀ U : Subgroup Y.Q} {I : Type} [Fintype I] (L : RelatorLayer U) (τ : Finset (Subgroup Y.Q × U)) (g : I → U → Br p U) (y : I → Subgroup Y.Q × U → Br p U) (s : I → Subgroup Y.Q → Br p U)
def IsFormArray {A P : Type} [CommRing A] (ev : P → A →+* ℂ_[p]) (c : P → I → ContinuousCharacterPoint p U) (lam : Fin L.h ⊕ Fin L.h → Finset I → A) (d : Finset I → Fin L.h ⊕ Fin L.h → Finset I → A) : Prop := (∀ j, lam j univ = 0) ∧ ∀ Ψ ω, ω * ∏ i, (c Ψ i).1 = 1 →
  (∀ T j K, ev Ψ (d T j K) = dl (fun i => (c Ψ i).1) (fun i => vl (c Ψ i) ∘ g i) ω L.δ T j K) ∧ (∀ b, IsTensorCocycle (c Ψ ·) (fun i => vl (c Ψ i) ∘ g i) ω b → ∑ j, ∑ K, ev Ψ (lam j K) * b (L.x j) K = FormArraySum τ (fun i => vl (c Ψ i) ∘ y i) (fun i => vl (c Ψ i) ∘ s i) b) ∧
    ∀ i, ∀ z ∈ ContinuousTwistedCocycles (invCharacter (c Ψ i).1), ∑ j, ev Ψ (lam j (univ.erase i)) * z (L.x j) = ∑ t ∈ τ, vl (c Ψ i) (y i t) * z t.2
variable {L τ g y s} {A P : Type} [CommRing A] {ev : P → A →+* ℂ_[p]} {c : P → I → ContinuousCharacterPoint p U} {lam d} (h : IsFormArray L τ g y s ev c lam d) (z : ∀ i (ψ : ContinuousCharacterPoint p U), vl ψ ∘ g i ∈ ContinuousTwistedCocycles ψ.1)
omit h z
end ProPGrothendieck.SO.X
