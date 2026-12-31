import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation.FourierTaylorExpansion
noncomputable section
open NumberField Filter Topology
open scoped Matrix
open ArtinSoluble.C.Zeta.EisensteinKronecker (chr tower tower_basis)
namespace ArtinSoluble.Z.K.ResidueDiscCover.FT
open ResidueDiscFormalGroup (At)
open CMTypeData.TowerAvatar (fl mat)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {L : Submodule ℤ (n × X.Φ → ℂ)} {G G' : (n × X.Φ → ℂ) → ℂ} {𝔾 : Grp k p} (Y : CoverType 𝔾 X.ι X.Φ X.conn)

structure Tay (G : (n × X.Φ → ℂ) → ℂ) (v : (n → 𝔾.G) → ℂ_[p]) : Prop where
  analyticAtZero₂ : AnalyticAt ℂ G 0
  sm : ∃ B, ∀ᶠ C : ℝ in atTop, ∀ ζ, HasGeometricBound (‖ζ‖ * C) B (ser X.ι ζ G)
  has : ∀ᶠ x in 𝔾.nhd n, Has (ser X.ι (zco X Y x) G) (v x)

variable {Y} {v v' : (n → 𝔾.G) → ℂ_[p]}

theorem Tay.mul : Tay Y G v → Tay Y G' v' → Tay Y (G * G') (v * v') := fun ⟨a, ⟨B, s⟩, h⟩ ⟨a', ⟨B', s'⟩, h'⟩ =>
  ⟨a.mul a', ⟨B * B', (s.and s').mono fun _ h ζ => by rw [ser_mul a a']; exact (h.1 ζ).mul (h.2 ζ)⟩,
    (h.and h').mono fun _ h => by rw [ser_mul a a']; exact h.1.mul h.2⟩

variable (Y)

end ArtinSoluble.Z.K.ResidueDiscCover.FT
