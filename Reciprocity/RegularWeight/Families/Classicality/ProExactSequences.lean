import Reciprocity.RegularWeight.Families.Classicality.IsogeniesOfTowers
import Reciprocity.RegularWeight.Families.Classicality.SupportPoints
import Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.PrismHomotopy
import Reciprocity.RegularWeight.Families.Classicality.ConeAnnihilation
import Reciprocity.RegularWeight.Families.Classicality.RestrictionToCell
import Reciprocity.RegularWeight.Families.Classicality.CentralElements
import Reciprocity.RegularWeight.Families.Classicality.UnipotentSubgroups
import Reciprocity.RegularWeight.Families.Classicality.CommutativeSquares
import Reciprocity.RegularWeight.Families.Classicality.Lemmas
import Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Reciprocity.RegularWeight.Analysis.PowerSeries.DecayStatements
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerConeLongExact
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) {T₁ T₂ T₃ : ComplexTower₂ R} (f : StrictTowerHom T₁ T₂) (g : StrictTowerHom T₂ T₃)

theorem proExact_of_strictShortExact (h : StrictShortExact U f g) : ComplexTower₂.Ses U f.hom g.hom where
  cf := tendsto_id
  cg := tendsto_id
  zero i := (h i).mono fun n hn j v => by
    have : (f.f n i).f j v ∈ LinearMap.ker ((g.f n i).f j) := by rw [← (hn j).2.2]; exact ⟨v, rfl⟩
    exact this
  surj i := (h i).mono fun n hn j => (hn j).2.1
  mid i := ⟨i, le_refl i, (h i).mono fun n hn j v hv => by
    have : v ∈ LinearMap.range ((f.f n i).f j) := by rw [(hn j).2.2]; exact hv
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw.trans (T₂.tr_id n i j v).symm⟩⟩
  inj i := ⟨i, le_refl i, (h i).mono fun n hn j v hv => by
    rw [(hn j).1 (hv.trans (map_zero _).symm)]; exact map_zero _⟩

theorem cone_long_exact (hW : T.TwLaw) (h : StrictShortExact U f g) (h1 : T₁.Bdd U) (h2 : T₂.Bdd U) (h3 : T₃.Bdd U) (θ : ∀ n, R n) :
    ∃ δ : ∀ j, (T₃.cone θ).L U j →ₗ[∀ n, R n] (T₁.cone θ).L U (j + 1), Function.Injective ((f.hom.cone θ).lm U 0) ∧
      ∀ j, LinearMap.range ((f.hom.cone θ).lm U j) = LinearMap.ker ((g.hom.cone θ).lm U j) ∧
        LinearMap.range ((g.hom.cone θ).lm U j) = LinearMap.ker (δ j) ∧
        LinearMap.range (δ j) = LinearMap.ker ((f.hom.cone θ).lm U (j + 1)) := by
  have hC : ∀ T : ComplexTower₂ R, T.Bdd U → (T.cone θ).Bdd U := fun T hT => ((hW R U).2.2.2.2.1 T θ).1 hT
  refine StrictLongExactSequence.lesStrict R U _ _ _ _ _ ((hW R U).2.2.2.2.2.1 _ _ _ _ _ θ (proExact_of_strictShortExact U f g h)) rfl rfl ?_ ?_
    (hC _ h1) (hC _ h2) (hC _ h3)
  · intro i
    filter_upwards [h i] with n hn j
    exact TowerConeFiniteExactness.coneInj (φ := mulC _ (θ n)) (φ' := mulC _ (θ n)) (f.f n i) (fun _ _ => by simp [mulC])
      (fun j => (hn j).1) j
  · intro i
    filter_upwards [h i] with n hn j v hv
    exact TowerConeFiniteExactness.coneKer (φ := mulC _ (θ n)) (φ' := mulC _ (θ n)) (φ'' := mulC _ (θ n)) (f.f n i)
      (fun _ _ => by simp [mulC]) (g.f n i) (fun _ _ => by simp [mulC]) (fun j => (hn j).2.2) j v hv
end TowerConeLongExact
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerLimitShortExact
theorem sesLim (hW : Classicality.T.TwLaw) : DegreewiseTowerProperties.T.ShortExactLimitCalculus := by
  unfold DegreewiseTowerProperties.T.ShortExactLimitCalculus
  intro R _ U θ b T₁ T₂ T₃ hS b1 b2 b3
  obtain ⟨f, g, h⟩ := hS
  obtain ⟨δ, hinj, hex⟩ := TowerConeLongExact.cone_long_exact U f g hW h b1 b2 b3 θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro j ⟨a, ha⟩ ⟨c, hc⟩
    exact ⟨a + c, IsogenyFromKilledKernel.pow_add_smul_eq_zero_of_exact b _ _ (hex j).1 a c ha hc⟩
  · intro hN j
    obtain ⟨a, ha⟩ := hN j
    obtain ⟨c, hc⟩ := hN (j + 1)
    exact IsogenyFromKilledKernel.isogOf b _ a c (IsogenyFromKilledKernel.pow_smul_ker_eq_zero_of_exact b _ _ (hex j).1 a ha) (IsogenyFromKilledKernel.exists_eq_pow_smul_of_exact b _ (δ j) (hex j).2.1 c hc)
  · intro hN j
    obtain ⟨c, hc⟩ := hN j
    have hk := IsogenyFromKilledKernel.exists_eq_pow_smul_of_exact b _ _ (hex j).1 c hc
    cases j with
    | zero => exact IsogenyFromKilledKernel.isogOf b _ 0 c (IsogenyFromKilledKernel.injKer b _ hinj) hk
    | succ k =>
      obtain ⟨a, ha⟩ := hN k
      exact IsogenyFromKilledKernel.isogOf b _ a c (IsogenyFromKilledKernel.pow_smul_ker_eq_zero_of_exact b (δ k) _ (hex k).2.2 a ha) hk
  · intro hA
    have kl : ∀ j, T₂.KillsCohomology₂ U j 1 := fun j i => (hA i j).mono fun n hn x => by
      have := hn
      exact Subsingleton.elim _ _
    have kc : ∀ j, (T₂.cone θ).KillsCohomology₂ U j 1 := fun j => by
      cases j with
      | zero => exact ((hW R U).2.2.2.2.1 T₂ θ).2.2.2.2.2.1 1 (kl 0)
      | succ k =>
        have := ((hW R U).2.2.2.2.1 T₂ θ).2.2.2.2.2.2.1 k 1 1 (kl k) (kl (k + 1))
        rwa [mul_one] at this
    have hz : ∀ j (x : (T₂.cone θ).L U j), x = 0 := fun j x => by
      have := (hW R U).2.2.2.1 (T₂.cone θ) j 1 (kc j) x
      rwa [one_smul] at this
    refine ⟨⟨0, fun x => ?_⟩, fun j => ?_⟩
    · have : x = 0 := hinj ((hz 0 _).trans (hz 0 _).symm)
      rw [this, smul_zero]
    · exact IsogenyFromKilledKernel.isogOf b (δ j) 0 0 (IsogenyFromKilledKernel.pow_smul_ker_eq_zero_of_exact b _ _ (hex j).2.1 0 fun z => by rw [hz j z, smul_zero])
        (IsogenyFromKilledKernel.exists_eq_pow_smul_of_exact b (δ j) _ (hex j).2.2 0 fun z => by rw [hz (j + 1) z, smul_zero])
end TowerLimitShortExact
end Classicality
end
end
section

namespace Classicality
theorem hS_holds (hE : DegreewiseTowerProperties.T.LadderExists) : Classicality.T.HS :=
  DegreewiseTowerProperties.hs_of hE (LadderCalculusIsogeny.ladCalc LevelShortExact.sesLv (TowerLimitShortExact.sesLim Classicality.twLaw_holds))
end Classicality
end
section

namespace Classicality
namespace IwahoriTowerComparison
open UnipotentCohomologyStatements
theorem towerCalculus_holds : Classicality.T.Calc := calc_holds twLaw_holds
theorem hsT : Classicality.T.HS := hS_holds ladderExists_holds
theorem cellDecomposition_holds : Classicality.T.CellDecomposition := cellDevissage_holds towerCalculus_holds
theorem altL : UnipotentCohomologyStatements.T.ShapiroLatticeCohomology := altL_holds antisymmetrizationKillsCoboundaries_holds alternatingCoefficientsUnique_holds IntegralDuality.elem (IntegralDuality.contiguousMapsAgree_of_elem IntegralDuality.elem)
theorem hS : UnipotentCohomologyStatements.T.CoSpec := coSpec_holds antisymmetrizationKillsCoboundaries_holds alternatingCoefficientsUnique_holds altL
theorem hN : UnipotentCohomologyStatements.T.CoNat := coNat_holds antisymmetrizationKillsCoboundaries_holds alternatingCoefficientsUnique_holds altL
theorem hE : UnipotentCohomologyStatements.T.CoEig := coEig_holds antisymmetrizationKillsCoboundaries_holds alternatingCoefficientsUnique_holds altL
theorem hB : UnipotentCohomologyStatements.T.CoBij := coBij_holds altL hS
theorem uGrp : Classicality.T.UnipotentCohomologyGroups := uGrp_holds hS hB hE (uInd_holds hS hB hN alternatingCoefficientsUnique_holds)
theorem uTop : Classicality.T.UnipotentTopCohomology := uTop_holds hS hB hE (uInd_holds hS hB hN alternatingCoefficientsUnique_holds) hN
  (topM_holds hS hB hN (heckeOnMainCoefficient_holds hS (coresL_holds antisymmetrizationKillsCoboundaries_holds alternatingCoefficientsUnique_holds altL cardD_holds) altL)) towerCalculus_holds coef_holds
theorem uFin : Classicality.T.UnipotentBoundedCohomology := uFin_holds towerCalculus_holds hsT coef_holds uGrp
theorem finIw : Classicality.T.IwahoriLevelBounds := iwahoriLevelBoundsOfInputs_holds cellDecomposition_holds uFin
theorem cea : Classicality.T.AbstractClassicality := abstractClassicalityOfInputs_holds towerCalculus_holds hsT coef_holds cellDecomposition_holds uGrp (unipotent_cohomology_annihilating_polynomial hS hB hN CentralElementTrivialAction.central_element_acts_trivially)
  uTop uFin monoA_holds wtFil_holds reidx_holds
end IwahoriTowerComparison
end Classicality
end
