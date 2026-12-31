import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.NonvanishingPeriods
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.LegendreRelation
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]

theorem Ω_ne_zero (σ : X.Φ) : X.Ω σ ≠ 0 := WeilPairingLegendre.Ω_ne_zero X σ

theorem Ω_comp {k' : Type} [Field k'] [NumberField k'] (X' : CMTypeData k' p) (i : k →+* k') (hj : X'.j = X.j)
    (h : ∀ σ, σ ∈ X'.Φ ↔ σ.comp i ∈ X.Φ) (σ : X'.Φ) : X'.Ω σ = X.Ω ⟨_, (h σ).1 σ.2⟩ :=
  WeilPairingLegendre.Ω_hom X' X (by rw [ι, ι, hj]) (.funLeft ℂ ℂ fun a => ((), ⟨_, (h a.2).1 a.2.2⟩)) (fun y => ⟨i y, rfl⟩) (by simp) |>.symm

theorem legendre {L : Submodule ℤ (n × X.Φ → ℂ)} (hL : tors L = X.M n) (c : Chart X.ι L) (v : n × X.Φ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L', tors L' = X.M n ∧ ∃ G, IsReg L' c.gen G ∧ ∀ x ∈ c.tube,
      ‖X.ι (fderiv ℂ c.θ x v / c.θ x - G x) +
        ∑ a : n × X.Φ, (X.Ω a.2 / X.ι (2 * π * Complex.I) - 1) * X.ι (π * (v ᵥ* c.H) a * star (x a))‖ ≤ ε :=
  WeilPairingLegendre.legendre X hL c v hε

end ArtinSoluble.Z.K.CMTypeData
