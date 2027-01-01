import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Equivariance
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility


namespace AbsoluteGrothendieck.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Tw
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_basis_expansion_HC_atEveryPrime (X : CtxAtEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ (h : ℕ) (a : Fin h → V) (π : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => π v i) ∧
      ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i) := by
  classical
  have hG := X.hyp.1
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p X.F hG.2.2.1 hG.2.2.2.1 V hV
  choose π hπ hπa using fun i => AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_free p ha) (Pi.single i 1)
  have ιc : Continuous (GaussFieldAbelConverse.zc p) := (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
  refine ⟨h, a, fun v i => π i v, hπ, fun ψ hψ => ?_⟩
  obtain ⟨f, -, hu⟩ := (free_basis_exists_homs p X.F V h a hV ha).2.2 1 ⟨IsLocallyConstant.const _, 0, fun _ => by simp⟩
    fun i => ψ (a i)
  have h1 := hu ψ ⟨⟨hψ.1, fun v w => by simpa using hψ.2 v w⟩, fun _ => rfl⟩
  have h2 := hu (fun v => ∑ i, GaussFieldAbelConverse.zc p (π i v) * ψ (a i)) ⟨⟨continuous_finsetSum _ fun i _ =>
    (ιc.comp (hπ i).1.domRestrict).mul continuous_const, fun v w => by
      simp only [Subgroup.coe_mul, (hπ _).2 _ v.2 _ w.2, map_add, add_mul, Finset.sum_add_distrib,
        MonoidHom.one_apply, Units.val_one, one_mul]⟩, fun j => by
      simp only [hπa, Pi.single_apply]
      rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]⟩
  exact congrFun (h1.trans h2.symm)

theorem zc_comp_isHom_mem_HC_atEveryPrime {V : Subgroup X.F} {l : X.F → ℤ_[p]} (hl : IsHom p V l) : (fun v : V => GaussFieldAbelConverse.zc p (l v)) ∈ ContinuousPadicComplexHoms p V :=
  ⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp hl.1.domRestrict, fun v w => by
    simp only [Subgroup.coe_mul, hl.2 _ v.2 _ w.2, map_add]⟩

theorem isHom_eq_sum_basis₂_atEveryPrime {V : Subgroup X.F} {h : ℕ} {a : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i)) {l : X.F → ℤ_[p]} (hl : IsHom p V l)
    {v : X.F} (hv : v ∈ V) : l v = ∑ i, l (a i) * π v i := by
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  apply hinj
  rw [hb _ (zc_comp_isHom_mem_HC_atEveryPrime hl) ⟨v, hv⟩, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]

variable {T : Pre0AtEveryPrime A} 
  

end

end AbsoluteGrothendieck.LevelTower.Xx
