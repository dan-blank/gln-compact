import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PointValues
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Tower
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : HyperbolicCurves.Cu X Q} {B D : Subgroup (padicAbsGaloisGroup p)} {y : Q}
theorem Nr_res_mem_of_closed_relIndex_ne_zero (c : IsClosed (B : Set (padicAbsGaloisGroup p))) (i : B.relIndex D ≠ 0) (X : ClosedCurveField p) : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ D → X.res s ∈ B := by
  have : (B.subgroupOf D).FiniteIndex := ⟨i⟩
  obtain ⟨U, u, e⟩ := isOpen_induced_iff.1 ((B.subgroupOf D).isOpen_of_isClosed_of_finiteIndex (c.preimage continuous_subtype_val))
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (u.mem_nhds (e.ge (B.subgroupOf D).one_mem))
  obtain ⟨a, rfl⟩ : ∃ a : Qb p, IntermediateField.adjoin ℚ_[p] {a} = E := (Field.exists_primitive_element ℚ_[p] E).elim fun a r =>
    ⟨a, by rw [← IntermediateField.lift_adjoin_simple, r, IntermediateField.lift_top]⟩
  have st : MulAction.stabilizer (padicAbsGaloisGroup p) a ≤ (IntermediateField.adjoin ℚ_[p] {a}).fixingSubgroup := (IntermediateField.le_iff_le _ _).1 (IntermediateField.adjoin_simple_le_iff.2 fun g => g.2)
  exact ⟨{X.c a}, Set.finite_singleton _, fun s m d => (Set.ext_iff.1 e ⟨_, d⟩).1 (h (st (X.c.injective ((c_res_eq_apply_c s a).trans (mem_Fx_iff_forall_apply_eq.1 m _ rfl)))))⟩
end
end ProPGrothendieck.CurvesOverTowers
