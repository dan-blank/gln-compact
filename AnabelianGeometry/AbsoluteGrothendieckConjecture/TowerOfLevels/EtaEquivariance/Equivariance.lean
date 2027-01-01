import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CongruenceSubgroup02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases

namespace AbsoluteGrothendieck.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Tw
variable {X : Ctx p} {A : Arith X}

theorem exists_basis_expansion_HC (X : Ctx p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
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

theorem zc_comp_isHom_mem_HC {V : Subgroup X.F} {l : X.F → ℤ_[p]} (hl : IsHom p V l) : (fun v : V => GaussFieldAbelConverse.zc p (l v)) ∈ ContinuousPadicComplexHoms p V :=
  ⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp hl.1.domRestrict, fun v w => by
    simp only [Subgroup.coe_mul, hl.2 _ v.2 _ w.2, map_add]⟩

theorem isHom_eq_sum_basis₂ {V : Subgroup X.F} {h : ℕ} {a : Fin h → V} {π : X.F → Fin h → ℤ_[p]}
    (hb : ∀ ψ ∈ ContinuousPadicComplexHoms p V, ∀ v : V, ψ v = ∑ i, GaussFieldAbelConverse.zc p (π v i) * ψ (a i)) {l : X.F → ℤ_[p]} (hl : IsHom p V l)
    {v : X.F} (hv : v ∈ V) : l v = ∑ i, l (a i) * π v i := by
  have hinj : Function.Injective (GaussFieldAbelConverse.zc p) :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  apply hinj
  rw [hb _ (zc_comp_isHom_mem_HC hl) ⟨v, hv⟩, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]

theorem hy_eq_sum_of_linear_relation (hy : EtaExistsUnique p) {g h h' : ℕ} (G : GaussField₂ p g) (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P)
    (P' : G.De → Fin h' → ℤ_[p]) (N : Matrix (Fin h') (Fin h) ℤ_[p])
    (he : G.HoldsOnOpenGaussSubgroup fun σ => ∀ i, P' σ i = ∑ s, N i s * P σ s) (i : Fin h') (k : Fin g) :
    G.hy P' i k = ∑ s, G.zp (N i s) * G.hy P s k := by
  obtain ⟨h1, h2⟩ := ((hy g h G).2.1 P hP).2.2.2.1 h' N.mulVecLin
  obtain ⟨T, h3, h4⟩ := he
  rw [(((hy g h' G).2.1 _ h1).2.1 P' ⟨T, h3, fun σ hσ => funext (h4 σ hσ)⟩).2, h2]
  simp

variable {T : Pre0 A} 
  

end
end AbsoluteGrothendieck.LevelTower.Xx
