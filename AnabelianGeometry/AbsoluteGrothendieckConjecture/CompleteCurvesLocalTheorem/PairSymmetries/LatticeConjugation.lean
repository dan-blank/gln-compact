import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ClosedGroupPair


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

theorem isHom_ab_and_ab_surjective (M : Mod X) : (∀ i, IsHom p M.V fun y => M.ab y i) ∧ ∀ a : M.B, ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  exact ⟨hP.2.2.1, hP.2.2.2.1⟩

variable (M' : Mod X) (V : Subgroup X.F) (hsym : ∀ v ∈ V, ∃ y : Sym M' M', y.Conj v)

def conjLatticeMap (v : V) : M'.B →ₗ[ℤ_[p]] M'.B := (Classical.choose (hsym v v.2)).q.toLinearMap

variable {M' V hsym}

theorem conjLatticeMap_ab₂ (v : V) (w : X.F) (hw : w ∈ M'.V) :
    conjLatticeMap M' V hsym v (M'.ab w) = M'.ab ((v : X.F) * w * (v : X.F)⁻¹) := by
  have hy := Classical.choose_spec (hsym v v.2)
  show (Classical.choose (hsym v v.2)).q (M'.ab w) = _
  rw [← (Classical.choose (hsym v v.2)).hq w hw, hy.2 w hw]

theorem sym_q_eq_conjLatticeMap₂ (v : V) (y : Sym M' M') (hy : y.Conj v) (a : M'.B) : y.q a = conjLatticeMap M' V hsym v a := by
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective M').2 a
  rw [conjLatticeMap_ab₂ v w hw, ← y.hq w hw, hy.2 w hw]

variable (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V)
include hnorm

theorem conjLatticeMap_mul₂ (v1 v2 : V) : conjLatticeMap M' V hsym (v1 * v2) = (conjLatticeMap M' V hsym v1).comp (conjLatticeMap M' V hsym v2) := by
  apply LinearMap.ext
  intro a
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective M').2 a
  have hw2 : (v2 : X.F) * w * (v2 : X.F)⁻¹ ∈ M'.V := (hnorm v2 v2.2 w).mp hw
  rw [LinearMap.comp_apply, conjLatticeMap_ab₂ _ w hw, conjLatticeMap_ab₂ v2 w hw, conjLatticeMap_ab₂ v1 _ hw2]
  congr 1
  simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]

theorem conjLatticeMap_eq_id_of_mem₂ (v : V) (hv : (v : X.F) ∈ M'.V) : conjLatticeMap M' V hsym v = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective M').2 a
  rw [conjLatticeMap_ab₂ v w hw, isHom_apply_conj₂ (isHom_ab_and_ab_surjective M').1 hv hw, LinearMap.id_apply]

omit hnorm in
theorem conjLatticeMap_one₂ : conjLatticeMap M' V hsym 1 = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨w, hw, rfl⟩ := (isHom_ab_and_ab_surjective M').2 a
  rw [conjLatticeMap_ab₂ 1 w hw]
  simp

variable (hsym)

def conjFormAction : V →* Module.End ℂ_[p] (Fin M'.h → ℂ_[p]) where
  toFun v := formPullbackLin (conjLatticeMap M' V hsym v⁻¹)
  map_one' := by
    apply LinearMap.ext; intro c
    show formPullback (conjLatticeMap M' V hsym 1⁻¹) c = c
    rw [inv_one, conjLatticeMap_one₂, formPullback_id₂]
  map_mul' v1 v2 := by
    apply LinearMap.ext; intro c
    show formPullback (conjLatticeMap M' V hsym (v1 * v2)⁻¹) c =
      formPullback (conjLatticeMap M' V hsym v1⁻¹) (formPullback (conjLatticeMap M' V hsym v2⁻¹) c)
    rw [formPullback_comp₂, mul_inv_rev, conjLatticeMap_mul₂ hnorm]

theorem conjFormAction_apply (v : V) (c : Fin M'.h → ℂ_[p]) :
    conjFormAction hsym hnorm v c = formPullback (conjLatticeMap M' V hsym v⁻¹) c := rfl

variable [hN : (M'.V.subgroupOf V).Normal]

def conjQuotientFormAction : V ⧸ M'.V.subgroupOf V →* Module.End ℂ_[p] (Fin M'.h → ℂ_[p]) :=
  QuotientGroup.lift (M'.V.subgroupOf V) (conjFormAction hsym hnorm) fun x hx => by
    apply LinearMap.ext; intro c
    rw [conjFormAction_apply, Module.End.one_apply]
    have hx' : ((x⁻¹ : V) : X.F) ∈ M'.V := by
      rw [Subgroup.mem_subgroupOf] at hx
      simpa using M'.V.inv_mem hx
    rw [conjLatticeMap_eq_id_of_mem₂ hnorm _ hx', formPullback_id₂]

theorem conjQuotientFormAction_mk (v : V) (c : Fin M'.h → ℂ_[p]) :
    conjQuotientFormAction hsym hnorm (QuotientGroup.mk v) c = formPullback (conjLatticeMap M' V hsym v⁻¹) c := rfl

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (A : Arith X.toBase) (M' : Mod X) (U1 : Subgroup (padicAbsGaloisGroup p))

variable {A M' U1}

variable (M') in
theorem isHom_form_ab₂ (c : Fin M'.h → ℂ_[p]) : isContinuousHomToCp p M'.V fun v : M'.V => form c (M'.ab v) := by
  obtain ⟨hom, -⟩ := isHom_ab_and_ab_surjective M'
  refine ⟨?_, fun u v => ?_⟩
  · unfold form
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ continuous_const
    have h1 : Continuous fun v : M'.V => M'.ab v i :=
      (continuousOn_iff_continuous_restrict.mp (hom i).1)
    exact ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont).comp h1
  · show form c (M'.ab ((u : X.F) * v)) = _
    rw [isHom_apply_mul hom u.2 v.2, latticeForm_add_right]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
