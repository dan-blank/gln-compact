import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.IdentityComponent

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (i : Ix h) (e : Fin r → Ix h)
  (V : A.P) (j : ℕ) (ψ ψ' : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) {l : Y.Q → ℂ_[p]}
variable (x) in
def j3c : (Fin r → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p] := Fintype.linearCombination _ fun k => kc ⊤ x i ψ.1 (e k)
include S fr
theorem coordinate_cocycle_spec (w) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 (j3c x i e ψ w) ∧ j3c x i e ψ w ∘ x = ∑ k, w k • kv i (e k) (ψ.1 ∘ x - 1) ∧ ∀ W, A.bz ψ.1 (j3c x i e ψ w) W = ∑ k, w k * A.bz ψ.1 (kc ⊤ x i ψ.1 (e k)) W := by
  have k := fun k => kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S fr characteristic_top_surfaceGroup ψ.2.1 i (e k)
  have z := fun T => (cocycle_sum_and_linearForm_map_sum T w ψ.2.1 fun j => (k j).1).1
  refine ⟨z .univ, funext fun a => by simp [j3c, Fintype.linearCombination_apply, ← fun j => (k j).2], fun W => ?_⟩
  rw [j3c, Fintype.linearCombination_apply]
  induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
  | empty => exact formValue_zero_cocycle ψ.2.1 W
  | cons a T _ ih => rw [Finset.sum_cons, Finset.sum_cons, twistedForm_smul_add A Y.odd W _ (k a).1 (z T), ih]
def jetCoeffGraph : Submodule ℂ_[p] ((Fin r → ℂ_[p]) × ℂ_[p]) where
  carrier := {y | (∀ n < j, isJetCoefficient V ψ.1 (j3c x i e ψ y.1) n 0) ∧ isJetCoefficient V ψ.1 (j3c x i e ψ y.1) j y.2}
  zero_mem' := by simpa using ⟨fun _ _ => isJetCoefficient_zero ψ.2.1, isJetCoefficient_zero ψ.2.1⟩
  add_mem' a b := by
    have := fun {n L L' w w'} => isJetCoefficient_smul_add (V := V) (j := n) (L := L) (L' := L') 1 (coordinate_cocycle_spec (A := A) S fr i e ψ w).1 (coordinate_cocycle_spec (A := A) S fr i e ψ w').1
    exact ⟨fun n l => by simpa using this (a.1 n l) (b.1 n l), by simpa using this a.2 b.2⟩
  smul_mem' c _ a := by
    have := fun {n L w} y => isJetCoefficient_smul_add (V := V) (j := n) (L := L) c (coordinate_cocycle_spec (A := A) S fr i e ψ w).1 ψ.2.1 y (isJetCoefficient_zero ψ.2.1)
    exact ⟨fun n l => by simpa using this (a.1 n l), by simpa using this a.2⟩
variable {i e V j ψ ψ'}
end ProPGrothendieck.HyperbolicCurves
