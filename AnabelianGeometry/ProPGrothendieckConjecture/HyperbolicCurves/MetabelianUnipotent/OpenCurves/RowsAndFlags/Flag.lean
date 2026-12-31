import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Division.ChartRing
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Eigenvectors
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.LevelPoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} (V : A.P) (j : ℕ) (ψ ψ' : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) {l : Y.Q → ℂ_[p]}
theorem rowFlag_U : dp_U p ⊤ Y.x := ⟨fun _ => trivial, fun ψ w z =>
  have k := (exponentialLogarithm_ec_holds p _ _ _ _ Y.odd Y.r1 Y.fr).2.2.2.1 ψ w z
  ⟨k.1, k.2.1, fun c a b => (k.2.2.2 ψ c a rfl b).2⟩⟩
theorem bz_eq_yv_dotProduct {ψ c} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : A.bz ψ c V = A.yv ⊤ Y.x ψ V ⬝ᵥ (c ∘ Y.x) := (rowsStatement_holds p X Y.odd _ A ⊤ _ _ Y.r1 Y.fr).2.1 ψ c V z
def classOfCoordinates : (Fin Y.r → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p] := Fintype.linearCombination _ fun k => ec ⊤ Y.x ψ.1 (Pi.single k.succ 1)
theorem classOfCoordinates_z (w) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 (classOfCoordinates ψ w) ∧ classOfCoordinates ψ w ∘ Y.x = Fin.cons 0 w ∧ ∀ W, A.bz ψ.1 (classOfCoordinates ψ w) W = ∑ k, w k * A.yv ⊤ Y.x ψ.1 W k.succ := by
  have z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 (classOfCoordinates ψ w) := by
    convert dp_sum .univ w ψ.2.1 fun k => (rowFlag_U.2 ψ.1 (Pi.single k.succ 1) ψ.2.1).1 using 2
    simp [classOfCoordinates, Fintype.linearCombination_apply]
  have e : classOfCoordinates ψ w ∘ Y.x = Fin.cons 0 w := funext fun a => by
    rcases a.eq_zero_or_eq_succ with rfl | ⟨a, rfl⟩ <;> simp [classOfCoordinates, Fintype.linearCombination_apply, dp_val rowFlag_U ψ.2.1, Pi.single_apply, (Fin.succ_ne_zero _).symm]
  exact ⟨z, e, fun W => by rw [bz_eq_yv_dotProduct W z, e]; simp [dotProduct, Fin.sum_univ_succ, mul_comm]⟩
def coeffOrderGraph : Submodule ℂ_[p] ((Fin Y.r → ℂ_[p]) × ℂ_[p]) where
  carrier := {y | (∀ n < j, isCoeffOfOrder V ψ.1 (classOfCoordinates ψ y.1) n 0) ∧ isCoeffOfOrder V ψ.1 (classOfCoordinates ψ y.1) j y.2}
  zero_mem' := by simpa using ⟨fun _ _ => isCoeffOfOrder_0 ψ.2.1, isCoeffOfOrder_0 ψ.2.1⟩
  add_mem' a b := by
    have := fun {n L L' w w'} => isCoeffOfOrder_lin (V := V) (j := n) (L := L) (L' := L') 1 (classOfCoordinates_z (A := A) ψ w).1 (classOfCoordinates_z (A := A) ψ w').1
    exact ⟨fun n l => by simpa using this (a.1 n l) (b.1 n l), by simpa using this a.2 b.2⟩
  smul_mem' c _ a := by
    have := fun {n L w} y => isCoeffOfOrder_lin (V := V) (j := n) (L := L) c (classOfCoordinates_z (A := A) ψ w).1 ψ.2.1 y (isCoeffOfOrder_0 ψ.2.1)
    exact ⟨fun n l => by simpa using this (a.1 n l), by simpa using this a.2⟩
variable {V j ψ ψ'}
end
end ProPGrothendieck.HyperbolicCurves
