import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.IntertwinerLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} {l : Q → ℂ_[p]} {x : Fin (r + 1) → Q}
def trivialGroupCharacter : CharacterSpace₂ p (⊤ : Subgroup Q) := ⟨1, ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩, fun _ o => (o trivial).elim⟩
theorem tr_trivialGroupCharacter : Tr (trivialGroupCharacter : CharacterSpace₂ p (⊤ : Subgroup Q)) := ⟨0, fun _ _ => one_pow _⟩
theorem z3_psi (hp : p ≠ 2) (hl : IsBoundedHom ⊤ l) : ∃ Ψ : ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Q), (∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 u = NormedSpace.exp (z * l u)) ∧ ∀ φ f, IsGermAt l trivialGroupCharacter φ f → (f, φ ∘ Ψ) ∈ k2T p := by
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p ⊤, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, ψ.1 u = NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl trivialGroupCharacter o).imp fun _ a _ u => (a u trivial).trans (one_mul _)
    · exact ⟨trivialGroupCharacter, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  exact ⟨Ψ, hΨ, fun φ f a => ⟨a.1, fun z o => (a.2 z _ o fun u _ => (hΨ z o u).trans (one_mul _).symm).symm⟩⟩
variable [CompactSpace Q] [T2Space Q]
variable [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] {X : ClosedCurveField p} (A : Cu X Q) (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p ⊤ x)
include A hp r1 fr
theorem z3_H : dp_H p ⊤ x := dp_h exponentialLogarithm_ec_holds ringLawsAndGerms_holds proTwoSectionsEllipticCurve_holds hp (fun _ _ _ => Iff.rfl) r1 fr (rowsStatement_holds p X hp Q A ⊤ r x r1 fr).1
variable (hl : IsBoundedHom ⊤ l) (x0 : l (x 0) ≠ 0)
include hl x0
end ProPGrothendieck.HyperbolicCurves
