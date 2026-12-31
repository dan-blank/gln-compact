import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
noncomputable section
open Filter Topology
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
variable {p : ℕ} [Fact p.Prime] {T : Type} {x y : ℂ_[p]} {r : ℝ}

theorem ultrametric_norm_add_le₈ (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
end ArtinSoluble.Z.K.ResidueDiscCover.Pair
