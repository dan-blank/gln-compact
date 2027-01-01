import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClassesAtPoint.ClassCocycle
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses

open AbsoluteGrothendieck.L0 (form)


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.PointClassCocycle
open AbsoluteGrothendieck.PointsSpecialisationsForms.Pl (gaussAut_inv_apply_apply)
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0

noncomputable section
open AbsoluteGrothendieck.L0 (Eqv)
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem point_beta_add₅_atEveryPrime (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem point_beta_zero₄_atEveryPrime : z.β 0 = 0 := by
  simp [PtAtEveryPrime.β, form]

theorem point_beta_neg₄_atEveryPrime (a : M.B) : z.β (-a) = -z.β a := by
  have h := point_beta_add₅_atEveryPrime z a (-a)
  rw [add_neg_cancel, point_beta_zero₄_atEveryPrime] at h
  linear_combination -h

theorem point_beta_mem_FF₂_atEveryPrime (a : M.B) : z.β a ∈ z.G.FF := by
  have hs : z.β a ∈ Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) := by
    refine Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ ?_ ?_
    · exact Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))
  have : z.β a ∈ (z.G.FF : Set z.G.CC) := by
    rw [z.G.FF_eq]
    exact subset_closure hs
  exact this

theorem point_beta_fixed_atEveryPrime (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := σ.2.2 _ (point_beta_mem_FF₂_atEveryPrime z a)

theorem point_beta_injective_atEveryPrime (hc : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  obtain ⟨c, hc0, hc⟩ := hc
  intro a b hab
  have h1 : z.β (a - b) = 0 := by
    rw [sub_eq_add_neg, point_beta_add₅_atEveryPrime, point_beta_neg₄_atEveryPrime, hab, add_neg_cancel]
  have h2 := hc (a - b)
  rw [h1, norm_zero] at h2
  have h3 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

def pointClassStabilizerAtEveryPrime (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  mul_mem' := by
    rintro σ τ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    show σ.1 (τ.1 x) = _
    rw [hb, map_add, point_beta_fixed_atEveryPrime, ha, point_beta_add₅_atEveryPrime]
    ring
  one_mem' := ⟨0, by rw [point_beta_zero₄_atEveryPrime, add_zero]; rfl⟩
  inv_mem' := by
    rintro σ ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have h := congrArg (σ⁻¹).1 ha
    rw [gaussAut_inv_apply_apply, map_add, point_beta_fixed_atEveryPrime] at h
    rw [point_beta_neg₄_atEveryPrime]
    linear_combination -h

theorem beta_classCocycle_eq_sub₂_atEveryPrime (x : z.G.CC) (σ : z.G.De) (h : σ ∈ pointClassStabilizerAtEveryPrime z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem classCocycle_mul₂_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ τ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x)
    (hτ : τ ∈ pointClassStabilizerAtEveryPrime z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hinj
  rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).mul_mem hσ hτ), point_beta_add₅_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hτ]
  have e : τ.1 x = x + z.β (z.P x τ) := by rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ hτ]; ring
  show σ.1 (τ.1 x) - x = _
  rw [e, map_add, point_beta_fixed_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hτ]
  ring

theorem classCocycle_inv₂_atEveryPrime (hinj : Function.Injective z.β) (x : z.G.CC) (σ : z.G.De) (hσ : σ ∈ pointClassStabilizerAtEveryPrime z x) :
    z.P x σ⁻¹ = -z.P x σ := by
  apply hinj
  rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ ((pointClassStabilizerAtEveryPrime z x).inv_mem hσ), point_beta_neg₄_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ]
  have e : σ.1 x = x + z.β (z.P x σ) := by rw [beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ]; ring
  have h := congrArg (σ⁻¹).1 e
  rw [gaussAut_inv_apply_apply, map_add, point_beta_fixed_atEveryPrime, beta_classCocycle_eq_sub₂_atEveryPrime z x _ hσ] at h
  linear_combination -h

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.PointClassCocycle



namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.ClassCocycleApproximation
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.PointClassCocycle AbsoluteGrothendieck.PointsSpecialisationsForms.Dx Filter
open AbsoluteGrothendieck.PointsSpecialisationsForms.Pl (gaussAut_inv_apply_apply)
open AbsoluteGrothendieck.PointsSpecialisationsForms.Xr (norm_gaussField_theta relIndex_le_card_of_coset_injective map_mem_FF_of_isometric gaussField_ev_comap)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem norm_beta_sub_step_le₂_atEveryPrime (s : StepAtEveryPrime z z') {μ : ℝ} (h0 : 0 ≤ μ) (hμ : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  classical
  have e : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, PtAtEveryPrime.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [e, PtAtEveryPrime.β, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map s.ι)), add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l hl => ?_
  rw [norm_mul, norm_gaussField_theta, one_mul, z'.G.io_norm, form]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i _ => ?_
  have h1 : ‖GaussFieldAbelConverse.zc p (a i)‖ ≤ 1 := by
    change ‖algebraMap ℚ_[p] ℂ_[p] (a i)‖ ≤ 1
    rw [norm_algebraMap']; exact (a i).2
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hμ l (fun ⟨j, hj⟩ => (Finset.mem_sdiff.1 hl).2
    (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)) i)

theorem exists_step_projection_eq_pow_smul₂_atEveryPrime (s : StepAtEveryPrime z z') (a : M'.B) : ∃ b : M.B, s.π a = (p : ℤ_[p]) ^ s.k • b := by
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M'
  obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
  choose b hb using ((s.hV v).1 hv).2
  exact ⟨b, funext fun i => by rw [← s.hπ v hv, hb]; rfl⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.ClassCocycleApproximation
