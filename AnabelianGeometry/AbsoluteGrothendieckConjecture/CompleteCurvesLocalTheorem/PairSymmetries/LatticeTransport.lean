import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserOpenGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserSymmetry
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ArithmeticSymmetries


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_beta_add₄ {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form_map_add, map_add, mul_add, Finset.sum_add_distrib]

theorem point_beta_zero₃ {X : Ctx p} {M : Mod X} (z : Pt M) : z.β 0 = 0 := by simp [Pt.β, form]

theorem continuous_point_beta {X : Ctx p} {M : Mod X} (z : Pt M) : Continuous z.β :=
  continuous_finsetSum _ fun j _ => continuous_const.mul
    ((AddMonoidHomClass.isometry_of_norm z.G.io z.G.io_norm).continuous.comp (continuous_form_right (z.c j)))

theorem transport_map_add_beta₃ {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)
    (x : z.G.CC) (b : M.B) : t.map (x + z.β b) = t.map x + z1.β (t.y.q b) := by
  have h : z1.G.io (chi p t.y.σ) * t.γ (z.β b) = z1.β (t.y.q b) := by
    simp only [Pt.β, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, t.lat.2.2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  unfold Tr.map
  rw [add_right_comm, map_add, mul_add, h]

theorem norm_transport_map_sub_le {X : Ctx p} {M M' M1 M1' : Mod X} {z : Pt M} {z' : Pt M'} {z1 : Pt M1} {z1' : Pt M1'}
    (s : Step z z') (s1 : Step z1 z1') (t : Tr z z1) (t' : Tr z' z1') (hC : s.Compat s1 t t')
    (hσ : t'.y.σ = 1) (μ : ℝ) (hμ : 0 ≤ μ) (x' : z'.G.CC) (κ : z.G.CC) (hx : ‖x' - s.φ κ‖ ≤ μ)
    (hl : ∀ l, l ∉ Set.range s.ι → ‖z'.G.θ l * z'.G.io (t'.a l)‖ ≤ μ) :
    ‖t'.map x' - s1.φ (t.map κ)‖ ≤ μ := by
  classical
  obtain ⟨h1, -, -, h4, h5⟩ := hC
  have hσ0 : t.y.σ = 1 := h1.symm.trans hσ
  let f : Fin (M'.d + 1) → z'.G.CC := fun l => z'.G.θ l * z'.G.io (t'.a l)
  have hold : ∑ l, (if l ∈ Set.range s.ι then f l else 0) = s.φ (∑ j, z.G.θ j * z.G.io (t.a j)) := by
    rw [sum_eq_sum_embedding_of_eq_zero s.ι _ (fun l h => if_neg h), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos ⟨j, rfl⟩, map_mul, s.φ_θ, s.mapCompEmbedding, ← h5]
  have hsplit : ∑ l, f l = ∑ l, (if l ∈ Set.range s.ι then f l else 0) +
      ∑ l, (if l ∈ Set.range s.ι then 0 else f l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  have e : t'.map x' - s1.φ (t.map κ) =
      t'.γ ((x' - s.φ κ) + ∑ l, (if l ∈ Set.range s.ι then 0 else f l)) := by
    unfold Tr.map
    rw [hσ, hσ0, chi_map_one₂, map_one, map_one, one_mul, one_mul, ← h4, ← map_sub]
    congr 1
    show x' + ∑ l, f l - _ = _
    rw [hsplit, hold, map_add]
    ring
  rw [e, t'.γ_norm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun l _ => ?_
  split_ifs with h
  · simpa using hμ
  · exact hl l h

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isFormCoboundaryNearOne_bounded {X : Ctx p} (M : Mod X) (c : Fin M.h → ℂ_[p]) (hc : M.ClosedFormHasWeight 1 c) :
    ∃ C : ℝ, ∀ (v : X.F) (b : ℂ_[p]), isFormCoboundaryNearOne M v c b → ‖b‖ ≤ C := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_form_right c).continuousOn
  have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen M.V M.ex.1
  have hq : ∀ q : X.F ⧸ M.V, ∃ C : ℝ, ∀ (v : X.F) (b : ℂ_[p]), (v : X.F ⧸ M.V) = q → isFormCoboundaryNearOne M v c b →
      ‖b‖ ≤ C := by
    intro q
    by_cases h : ∃ (v : X.F) (b : ℂ_[p]), (v : X.F ⧸ M.V) = q ∧ isFormCoboundaryNearOne M v c b
    · obtain ⟨v0, b0, h0, hs0⟩ := h
      refine ⟨‖b0‖ + K, fun v b hv hs => ?_⟩
      have hw : v0⁻¹ * v ∈ M.V := QuotientGroup.eq.1 (h0.trans hv.symm)
      rw [isFormCoboundaryNearOne_mul_eq_add M v0 (v0⁻¹ * v) hw c hc b0 b hs0 (by rwa [mul_inv_cancel_left])]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hK _ (Set.mem_univ _)))
    · exact ⟨0, fun v b hv hs => absurd ⟨v, b, hv, hs⟩ h⟩
  choose C hC using hq
  obtain ⟨C0, hC0⟩ := (Set.finite_range C).bddAbove
  exact ⟨C0, fun v b hs => (hC _ v b rfl hs).trans (hC0 ⟨_, rfl⟩)⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
