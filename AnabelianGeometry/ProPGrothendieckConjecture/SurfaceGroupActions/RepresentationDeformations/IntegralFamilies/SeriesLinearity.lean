import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CoefficientOperators
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ}
variable {V σ : Type} (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p])
variable [Group V] [TopologicalSpace V]
omit [Group V] in
theorem mk_cm {a : V → PS p σ} (h : ∀ I, Continuous fun v => a v I) {b : V → PS p σ} (h' : ∀ I, Continuous fun v => b v I) (I) : Continuous fun v => (a v * b v) I := by
  classical
  show Continuous fun v => coeff I (a v * b v)
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun x _ => (h _).mul (h' _)
theorem mk_dense [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (D : Subgroup V)
    (c : IsClosed (D : Set V)) (m : ∀ i, Sum.elim a b i ∈ D) (y) : y ∈ D :=
  ProSigmaSurfaceGroups.mem_of_isClosed_of_surface_generators_mem (P := {p}) ⟨h.1, h.2.1, fun G _ _ c => h.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _)))⟩
    (fun U _ u v => let ⟨_, e⟩ := hP U.toSubgroup U.isOpen U.isNormal'; (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))) D c
    (fun i => m (.inl i)) (fun i => m (.inr i)) y
end ProPGrothendieck.SurfaceGroupOuterActions.M
