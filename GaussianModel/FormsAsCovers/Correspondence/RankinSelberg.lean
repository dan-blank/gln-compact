import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses
import GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors
import GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues
import GaussianModel.RankTwo.Automorphic.Primes.ConvolutionPole

noncomputable section
namespace FormsAsCovers.Close
open Filter Topology ComplexConjugate Automorphic Automorphic.Primes
open Complex (I)
open AutomorphicGLn.Statement (Forms ResidueFieldSize powerSums tensor)
variable {k : Type} [Field k] [NumberField k]

def Tempered (α : Place k → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∀ z ∈ α v, ‖z‖ = 1

theorem norm_powerSum_le {s : Multiset ℂ} {r : ℝ} (h : ∀ z ∈ s, ‖z‖ ≤ r) (j : ℕ) : ‖(s.map (· ^ j)).sum‖ ≤ s.card * r ^ j := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (r ^ j) ?_).trans (by simp))
  simp only [Multiset.forall_mem_map_iff, norm_pow]
  exact fun z m => by grw [h z m]

open SteinbergRankThree.Analysis.Covers in
theorem euler_of_tempered {β : Place k → Multiset ℂ} {g : Place k → ℂ} {d : ℕ} {θ : ℝ} (card : ∀ v, (β v).card = d) (lt : θ < 1)
    (bound : ∀ v, ∀ z ∈ β v, ‖z‖ ≤ (pnorm v : ℝ) ^ θ) (large : ∀ᶠ v in cofinite, (β v).sum = g v ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) :
    Euler g (AutomorphicGLn.Statement.euler (powerSums β)) := by
  classical
  have S (σ : ℝ) (l : 1 < σ) : Summable fun v => ‖onPrimes g v‖ / (pnorm v : ℝ) ^ σ := by
    refine (((summable_ideals k l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left (d : ℝ)).of_norm_bounded_eventually ?_
    filter_upwards [large] with v ⟨e, le⟩
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold onPrimes; split_ifs
    · simpa [e, card] using norm_powerSum_le le 1
    · simp
  obtain ⟨σ, l, one⟩ := exists_between (max_lt lt one_half_lt_one)
  rw [max_lt_iff] at l
  let c (x : Place k × ℕ+) := powerSums β x / (x.2 : ℕ) - if x.2 = 1 then onPrimes g x.1 else 0
  have fin := eventually_cofinite.1 large
  have rest : Summable fun x => ‖c x‖ / (GaussianFoundations.HeckeCharacters₂.size x : ℝ) ^ σ := by
    refine ((((Primes.higher (F := k) (σ := σ) (by linarith)).comp_injective (Function.injective_id.prodMap PNat.natPred_injective)).add
      (summable_major fin.toFinset (sub_pos.2 l.1))).mul_left (d : ℝ)).of_norm_bounded_eventually ?_
    filter_upwards [(fin.prod (Set.finite_singleton (1 : ℕ+))).eventually_cofinite_notMem] with ⟨v, j⟩ n
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Function.comp, Prod.map, id, PNat.natPred_add_one, show j.natPred = 0 ↔ j = 1 from PNat.natPred_inj (n := 1), major, Set.Finite.mem_toFinset]
    by_cases e : j = 1 ∧ (pnorm v).Prime
    · have := (not_not.1 (not_and'.1 n e.1)).1
      rw [show c (v, j) = 0 by simp [c, onPrimes, e, powerSums, this], norm_zero, zero_div]
      positivity
    have le : ‖c (v, j)‖ ≤ ‖powerSums β (v, j)‖ := by
      simpa [c, onPrimes, ← ite_and, e] using div_le_self (norm_nonneg (powerSums β (v, j))) (Nat.one_le_cast.2 j.pos)
    have p := pnorm_pos v
    grw [le, ite_eq_right e, powerSums]
    split_ifs with bad
    · grw [norm_powerSum_le (bound v), card, mul_div_assoc]
      gcongr
      refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
      simp only [GaussianFoundations.HeckeCharacters₂.size, Nat.cast_pow]
      rw [Real.rpow_sub (by positivity), Real.rpow_pow_comm p.le, one_div_div]
    · grw [norm_powerSum_le (not_not.1 bad).2]
      simp [card, GaussianFoundations.HeckeCharacters₂.size, div_eq_mul_inv]
  refine ⟨S, fun s => Complex.exp (∑' x, c x / GaussianFoundations.HeckeCharacters₂.size x ^ s), fun s r =>
    ⟨(dirichlet_deriv rest (by linarith) (by linarith)).1.cexp, Complex.exp_ne_zero _⟩, fun s r => ?_⟩
  have a : HasSum (fun x : Place k × ℕ+ => (if x.2 = 1 then onPrimes g x.1 else 0) / GaussianFoundations.HeckeCharacters₂.size x ^ s) (primeSeries g s) :=
    ((Prod.mk_left_injective (1 : ℕ+)).hasSum_iff (by simp +contextual [eq_comm])).1
      (((S _ r).of_norm_bounded fun v => (norm_div_cpow (s := s) (by linarith) (onPrimes g v) (pnorm v)).le).hasSum.congr_fun (by simp [GaussianFoundations.HeckeCharacters₂.size]))
  have b : Summable fun x => c x / GaussianFoundations.HeckeCharacters₂.size x ^ s := rest.of_norm_bounded fun x =>
    (norm_div_cpow (by linarith) _ _).trans_le (div_rpow_le (norm_nonneg _) (by linarith) (by linarith) _)
  rw [← Complex.exp_add, ← (b.hasSum.add a).tsum_eq]
  simp only [c, sub_div, sub_add_cancel, div_div]; rfl

variable {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) {σ τ : F.Form}
include P

end FormsAsCovers.Close
