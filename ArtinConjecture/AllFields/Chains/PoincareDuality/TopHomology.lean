import ArtinConjecture.AllFields.Chains.PoincareDuality.TopCycleBoundary
noncomputable section
open Filter Topology
namespace ArtinAllFields.Ch.PD
variable {Γ V M : Type} [Group Γ] [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : Set V} [MulAction Γ X] {D n : ℕ} {B : Set X}

theorem IsProper.exists_cycle (h : IsProper Γ X) (o : Orient X D) (inv : o.Inv Γ) (cp : IsCompact B) :
    ∃ z : List X → ℤ, IsCh (1 : Representation ℤ Γ ℤ) (D + 1) z ∧ Off B (bdry z) ∧ ∀ p ∈ B, pair (o.θ p) z = 1 := Top.cycle h o inv cp

theorem IsProper.bounds (h : IsProper Γ X) (o : Orient X D) (cp : IsCompact B) {ρ : Representation ℤ Γ M} {x : List X → M} (ch : IsCh ρ n x) (lt : D < n)
    (cl : Off B (bdry x)) (deg : ∀ p ∈ B, pair (o.θ p) x = 0) : ∃ y, IsCh ρ (n + 1) y ∧ Off B (x - bdry y) := Top.bounds h o cp ch lt cl deg

end ArtinAllFields.Ch.PD
