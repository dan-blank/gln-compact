import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernelStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CompatiblePairs

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p n : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ A₂ D : CurveWithCusps X} {A' A₁' A₂' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {H G : Subgroup X.Au}
theorem k_up (o : A.IsCoveringGroup H) (l : H ≤ G) (m : G ≤ A.J) : A.IsCoveringGroup G := ⟨m, o.2.1.imp fun _ a => ⟨a.1, fun s u => l (a.2 s u)⟩, fun V v c s u e => l (o.2.2 V v c s u e)⟩
theorem k_tr (a : A.IsCoveringWithSameCusps A₁) (b : A₁.IsCoveringWithSameCusps A₂) : A.IsCoveringWithSameCusps A₂ := ⟨((Op_iff_of_Le a _).1 b.1).1, b.2.trans a.2⟩
theorem k_le (a : A.IsCoveringWithSameCusps A₁) (b : A.IsCoveringWithSameCusps A₂) (l : A₂.J ≤ A₁.J) : A₁.IsCoveringWithSameCusps A₂ := ⟨(Op_iff_of_Le a _).2 ⟨b.1, l⟩, b.2.trans a.2.symm⟩
theorem normalizes_of_mem_geometric {s} (j : s ∈ A.J) : A.NormalisesGroupAndCusps s := ⟨fun _ => (mul_mem_cancel_right (inv_mem j)).trans (mul_mem_cancel_left j), fun V => ⟨fun c => by simpa using (A.st _ c).2 _ (inv_mem j), fun c => (A.st V c).2 s j⟩⟩
theorem apply_eq_one_of_mem_proPKernel {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (ix : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {π : X.Au → Q} (m : ∀ s ∈ A.J, ∀ t ∈ A.J, π (s * t) = π s * π t)
    (h : ∀ O : OpenSubgroup Q, ∃ H, A.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ A.J ∧ π s ∈ O) {s} (k : s ∈ ProPQuotientKernel₂ A) : π s = 1 := by_contra fun o => by
  obtain ⟨O, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (Ne.symm o)
  obtain ⟨H, a, b⟩ := h O.toOpenSubgroup
  have e : H.subgroupOf A.J = O.toSubgroup.comap (.mk' (fun s : A.J => π s) fun s t => m _ s.2 _ t.2) := SetLike.ext fun s : A.J => (b s).trans (and_iff_right s.2)
  obtain ⟨j, i⟩ := ix O.toOpenSubgroup
  exact u ((b s).1 (Subgroup.mem_sInf.1 k H ⟨a, e ▸ inferInstance, ((Nat.dvd_prime_pow Fact.out).1 (by rw [Subgroup.relIndex, e, Subgroup.index_comap, ← i]; exact Subgroup.relIndex_dvd_index_of_normal ..)).imp fun _ c => c.2⟩)).2 rfl
end ProPGrothendieck.CurvesOverTowers.K
