import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V σ : Type} [Group V] [TopologicalSpace V]
section
variable {σ τ : Type}
variable (p σ) in
def s3O : Subring (PS p σ) where
  carrier := {f | ∀ I, ‖coeff I f‖ ≤ 1}
  mul_mem' a b I := by
    classical
    rw [coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => (norm_mul_le _ _).trans (mul_le_one₀ (a _) (norm_nonneg _) (b _))
  one_mem' I := by classical rw [coeff_one]; split_ifs <;> simp
  add_mem' a b I := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a I) (b I))
  zero_mem' I := by simp
  neg_mem' a I := by rw [map_neg, norm_neg]; exact a I
end
theorem mk_ind [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (D : Submonoid V)
    (c : IsClosed (D : Set V)) (m : ∀ i, Sum.elim a b i ∈ D) (y) : y ∈ D :=
  mk_dense hP h ⟨D, fun {x} u => closure_minimal (by rintro _ ⟨n, rfl⟩; exact pow_mem u n) c ((closure_range_zpow_eq_pow x).le (subset_closure ⟨-1, zpow_neg_one x⟩))⟩ c m y
omit [Group V] in
theorem mk_cl {f h : V → PS p σ} (a : ∀ I, Continuous fun v => f v I) (b : ∀ I, Continuous fun v => h v I) : IsClosed {v | f v = h v} := by
  convert isClosed_iInter fun I => isClosed_eq (a I) (b I)
  exact Set.ext fun v => ⟨fun e => Set.mem_iInter.2 (congrFun e), fun e => funext fun I => (Set.mem_iInter.1 e I :)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.M
