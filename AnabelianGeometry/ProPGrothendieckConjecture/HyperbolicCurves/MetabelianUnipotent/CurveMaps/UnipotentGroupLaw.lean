import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.WeightZeroPreserved
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.SurfaceGroupOuterActions
section
variable {k Q : Type} [NormedField k] [Group Q] [TopologicalSpace Q]
def muE (x : Q) : MetabelianPolynomialFunctions k Q →ₐ[k] k := (Pi.evalAlgHom k (fun _ => k) x).comp (MetabelianPolynomialFunctions k Q).val
theorem mu_mu {x y z : Q} (e : x * y = z) : IsUnipotentPointProduct (k := k) (muE x) (muE y) (muE z) := fun _ _ _ _ h => e ▸ h x y
theorem continuous_metabelianPolynomialFunctions (f : MetabelianPolynomialFunctions k Q) : Continuous f.1 := (Algebra.adjoin_le fun _ h => h.1 : MetabelianPolynomialFunctions k Q ≤ continuousSubalgebra) f.2
theorem mu_ad {m : Q → k} (c : Continuous m) (a : ∀ x y, m (x * y) = m x + m y) : m ∈ MetabelianPolynomialFunctions k Q := Algebra.subset_adjoin ⟨c, ⟨2, fun l e => by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 e
  funext z; simp [a]⟩, fun u o x => by
  have : m u = 0 := Abelianization.commutator_subset_ker (MonoidHom.mk' (fun x => Multiplicative.ofAdd (m x)) a) (Subgroup.commutator_mono le_top le_top o)
  rw [a, this, add_zero]⟩
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem mu_co (Y : ClosedProPSurfaceGroup p) : ∃ L : Ix Y.g → MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, LinearIndependent (PadicAlgCl p) L ∧ (∀ j, Ad' (L j)) ∧ ∀ j k, (L j).1 (Sum.elim Y.a Y.b k) = if j = k then 1 else 0 := by
  choose c c1 c2 c3 using A.exists_coordinate_hom_dual_to_generators (proP_su_group Y) Y.sf
  have a : ∀ j x y, algebraMap ℚ_[p] (PadicAlgCl p) (c j (x * y)) = algebraMap ℚ_[p] _ (c j x) + algebraMap ℚ_[p] _ (c j y) := fun j x y => by rw [c2, PadicInt.coe_add, map_add]
  obtain ⟨L, l1, l2⟩ : ∃ L : Ix Y.g → MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q, (∀ j, Ad' (L j)) ∧ ∀ j k, (L j).1 (Sum.elim Y.a Y.b k) = if j = k then 1 else 0 :=
    ⟨fun j => ⟨_, mu_ad ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp (c1 j))) (a j)⟩, a, fun j k => by
      show algebraMap ℚ_[p] (PadicAlgCl p) (c j _) = _
      rw [c3]; split_ifs <;> simp⟩
  refine ⟨L, Fintype.linearIndependent_iff.2 fun g e k => ?_, l1, l2⟩
  have := congrArg (muE (Sum.elim Y.a Y.b k)) e
  rw [map_sum, map_zero, Finset.sum_eq_single k (fun j _ n => by rw [map_smul, show muE _ (L j) = _ from l2 j k, if_neg n, smul_zero]) (by simp), map_smul, show muE _ (L k) = _ from l2 k k] at this
  simpa using this
end ProPGrothendieck.HyperbolicCurves
