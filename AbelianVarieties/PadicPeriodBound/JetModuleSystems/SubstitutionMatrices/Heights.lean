import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.Units
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.Scales

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW MvPolynomial
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R σ τ : Type} [CommRing R] [Fintype σ] {q w : ℕ} [hq : Fact q.Prime] (N : RingSeminorm R)
theorem le_n1 (p : MvPolynomial τ R) (e) : N (p.coeff e) ≤ n1 N p := by
  rw [n1_eq N p (Finset.subset_insert e _)]
  exact Finset.single_le_sum (f := fun m => N (p.coeff m)) (fun _ _ => apply_nonneg _ _) (Finset.mem_insert_self _ _)
theorem aff_norm (g : ℕ → Matrix σ σ R) (a : ℕ → σ → R) {H : ℝ} (h1 : N 1 ≤ 1) (hH : 1 ≤ H) (h : ∀ r < w, ∀ y, N (a r y) ≤ H ∧ ∀ z, N (g r y z) ≤ H) (e) :
    n1 N (aff w g a (monomial e 1)) ≤ ((card σ + 1) * H) ^ Finsupp.weight (wt q w) e := by
  rw [aff, aeval_monomial, map_one, one_mul]
  refine sn_mono (coeffL1Seminorm _ N) (by rwa [coeffL1Seminorm_one]) _ (wt q w) _ (fun y => le_trans ?_ (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) hH)
    (pow_ne_zero _ hq.out.ne_zero))) e
  refine (map_add_le_add _ _ _).trans ((add_le_add ((coeffNorm_sum_le₂ _ _ _).trans (Finset.sum_le_sum (g := fun _ => H * 1) fun z _ =>
    coeffNorm_mul_le₂ _ (by rw [coeffL1Seminorm_C]; exact (h _ y.2.2 _).2 _) (by rwa [coeffL1Seminorm_X]))) ((coeffL1Seminorm_C _ _).trans_le (h _ y.2.2 _).1)).trans_eq ?_)
  simp [add_mul]
end

end JetModuleSystems.S
