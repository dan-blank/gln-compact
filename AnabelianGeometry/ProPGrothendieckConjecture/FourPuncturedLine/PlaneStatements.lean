import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N
section
variable {l : ℕ} [Fact l.Prime] {w : ℕ} {G Z : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l G Z) (g : G → End ℚ_[l] (Fin w → ℚ_[l])) {E : Subfield ℂ_[l]} (a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l]))
def pl : Submodule ℂ_[l] (ℂ_[l] ⊗[ℚ_[l]] (Fin w → ℚ_[l])) := ⨅ e, End.eigenspace ((a e).baseChange ℂ_[l]) e.1
def ActsOnPlaneAs (B : End ℚ_[l] (Fin w → ℚ_[l])) (A : End ℂ_[l] (pl a)) : Prop := ∀ v, (A v).1 = B.baseChange ℂ_[l] v
def HasRankTwoOverNumberField : Prop := NumberField E ∧ finrank ℚ_[l] (a 1).range = 2 * finrank ℚ E
variable {U : Submodule ℚ_[l] (Fin w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z))
def lp : Set (pl a →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z) := {f | ∃ h, ∃ j ∈ L, f = (j ∘ₗ (a 1).codRestrict U h).baseChange ℂ_[l] ∘ₗ (pl a).subtype}
def IsEndomorphismLatticeOnPart : Prop := HasRankTwoOverNumberField a ∧ IndependenceExtendsToPadics L ∧ (a 1).range ≤ U ∧ (∀ σ ∈ (C.H : Set G) ∪ C.I, g σ * a 1 = g σ ∧ (g σ).ker ≤ (a 1).ker ∧ ∀ e, Commute (g σ) (a e)) ∧ ∀ j ∈ L, (∀ i, C.q i ∘ₗ j ∈ L) ∧
  (∀ e, ∃ j' ∈ L, ∀ v v' : U, v'.1 = a e v → j' v = j v') ∧ (∀ σ ∈ C.H, ∀ v v' : U, a 1 v = v → v'.1 = g σ v → j v' = C.t σ (j v)) ∧ ∀ σ ∈ C.I, ∃ j' ∈ L, ∀ v v' : U, a 1 v = v → v'.1 = g σ v → j' v = C.t σ⁻¹ (j v')
def IsFullAndSimpleLattice : Prop := finrank ℂ_[l] (Submodule.span ℂ_[l] (lp a L)) = 4 ∧ ∀ D ≤ Submodule.span ℂ_[l] (lp a L), (∀ f ∈ D, (∀ i, (C.q i).baseChange ℂ_[l] ∘ₗ f ∈ D) ∧
  ∀ σ ∈ C.I, ∀ A, ActsOnPlaneAs a (g σ) A → (C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ f ∘ₗ A ∈ D) → D = ⊥ ∨ finrank ℂ_[l] D = 4
end
def ForallWeightedModuleData (T : ∀ (l : ℕ) [Fact l.Prime] (w : ℕ) (G Z : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (_ : Cy l G Z) (_ : G → End ℚ_[l] (Fin w → ℚ_[l])) (E : Subfield ℂ_[l]) (_ : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l]))
    (U : Submodule ℚ_[l] (Fin w → ℚ_[l])), Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (w : ℕ) (G Z : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] C g E a U L, IsEndomorphismLatticeOnPart C g a L → IsFullAndSimpleLattice C g a L → T l w G Z C g E a U L
def A0 : Prop := ForallWeightedModuleData fun l _ _ G Z _ _ _ C g E a _ L => (∃ g' : G → End ℚ_[l] (a 1).range, C.AttainsHomBound g' ∧ ∀ σ ∈ C.H, ∀ v, (g' σ v).1 = g σ v) ∧ (∀ R : Subfield ℂ_[l], E ≤ R → finrank R (Submodule.span R (lp a L)) = 4) ∧
  ∀ f : pl a →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z, f ∈ Submodule.span ℂ_[l] (lp a L) ↔ ∀ σ ∈ C.H, ∀ A, ActsOnPlaneAs a (g σ) A → f ∘ₗ A = (C.t σ).baseChange ℂ_[l] ∘ₗ f
def A1 : Prop := ForallWeightedModuleData fun l _ _ G _ _ _ _ C g _ a _ _ => finrank ℂ_[l] (pl a) = 2 → ∀ v ∈ pl a, v ≠ 0 → ∃ σ ∈ (C.H : Set G) ∪ C.I, ∀ c : ℂ_[l], (g σ).baseChange ℂ_[l] v ≠ c • v
end ProPGrothendieck.FourPuncturedLine.A
