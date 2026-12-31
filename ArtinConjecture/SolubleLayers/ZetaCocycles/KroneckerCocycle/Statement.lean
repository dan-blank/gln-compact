import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerDefs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
open ArtinSoluble.P ArtinSoluble.P.Phase
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p)

abbrev AdelicDistribution (k : Type) [Field k] [NumberField k] (p : ℕ) [Fact p.Prime] (n : Type) : Type :=
  ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]

structure IsDist {n : Type} (μ : AdelicDistribution k p n) : Prop where
  bound : ∀ f, Continuous f → HasCompactSupport f → ∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ‖μ f‖ ≤ r
  witt : ∀ f, Continuous f → HasCompactSupport f → (∀ x, f x ∈ Witt p) → μ f ∈ Witt p

def KatzCocycle : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (G : Config k n), G.Fits X →
    ∃ μ : List G.V → AdelicDistribution k p n, (∀ s, IsDist (μ s)) ∧ (∀ s, G.Bdry s → μ s = 0) ∧
      ∀ H : G.V → _, IsMetric (X.gl.comp G.ρ) H → ∃ β, IsCochain (X.gl.comp G.ρ) β ∧
        ∀ x (m : ℕ), m ≠ 0 → box univ x (m : k) ⊆ G.supp → ∀ e v,
          μ (.ofFn v) (X.test x m e) = X.per e * X.kron H β v (X.frac (schwartz (insert G.w₂ X.conn) x m) e)

variable {X} {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C} {f : ℕ}
  {κ : Type} [Field κ] [Fintype κ] [CharP κ p]

end ArtinSoluble.Z.K
