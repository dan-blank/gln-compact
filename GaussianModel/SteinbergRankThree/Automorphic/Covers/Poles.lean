import GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors
import GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import GaussianModel.RankTwo.Automorphic.Primes.HeckeResidues
import GaussianModel.RankTwo.Automorphic.Primes.ConvolutionPole

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open NumberField Filter Topology Finset Real ComplexConjugate Automorphic Automorphic.Local Automorphic.Conductor GaussianFoundations.HeckeCharacters₂
open Complex (I)

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {f χ : G → ℂ} {d : ℕ}

variable [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G)

open GaussianFoundations.Zeros.LFun in
theorem euler_char (h : IsChar d f) : Euler (f <| W.Fr ·) fun s => Complex.exp (LSeries (GaussianFoundations.Zeros.LFun.logCoeff (W.terms f)) s) := by
  obtain ⟨b, le, sum, -, large⟩ := exists_traces W h
  replace le := le isChar_one
  replace sum := mul_one f ▸ sum isChar_one
  let g := onPrimes (f <| W.Fr ·)
  have S (σ : ℝ) (l : 1 < σ) : Summable fun v => ‖g v‖ / (pnorm v : ℝ) ^ σ :=
    (((summable_ideals F l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left (d : ℝ)).of_nonneg_of_le (fun _ => by positivity)
      fun v => mul_le_mul_of_nonneg_right (by simp only [g, onPrimes]; split_ifs <;> simp [h.norm_le]) (by positivity)
  let c (x : Power F) := b 1 x / (x.2 : ℕ) - if x.2 = 1 then g x.1 else 0
  have rest : Summable fun x => ‖c x‖ / (size x : ℝ) ^ (3 / 4 : ℝ) := by
    refine (((Primes.higher (F := F) (σ := 3 / 4) (by norm_num)).comp_injective (Function.injective_id.prodMap PNat.natPred_injective)).mul_left
      (d : ℝ)).of_norm_bounded_eventually ?_
    filter_upwards [((eventually_cofinite.1 large).prod (Set.finite_singleton (1 : ℕ+))).eventually_cofinite_notMem] with ⟨v, k⟩ n
    rw [norm_of_nonneg (by positivity)]
    simp only [Function.comp, Prod.map, id, PNat.natPred_add_one, show k.natPred = 0 ↔ k = 1 from PNat.natPred_inj (n := 1)]
    split_ifs with e
    · have := not_not.1 (not_and'.1 n e.1) (matches_trivial W) (GaussianFoundations.Statement.Hecke.primitive_of_top _ rfl)
      simp [c, g, onPrimes, e, this, values, GaussianFoundations.Statement.Hecke.one_χ v.ne_bot]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le (v, k))) (by positivity)
    simpa [c, g, onPrimes, ← ite_and, e] using div_le_self (norm_nonneg (b 1 (v, k))) (Nat.one_le_cast.2 k.pos)
  refine ⟨S, fun s => Complex.exp (∑' x, c x / size x ^ s), fun s l => ⟨(dirichlet_deriv rest (by simp) (by linarith)).1.cexp, Complex.exp_ne_zero _⟩, fun s l => ?_⟩
  have a : HasSum (fun x : Power F => (if x.2 = 1 then g x.1 else 0) / size x ^ s) (primeSeries (f <| W.Fr ·) s) :=
    ((Prod.mk_left_injective (1 : ℕ+)).hasSum_iff (by simp +contextual [eq_comm])).1
      (((S _ l).of_norm_bounded fun v => (norm_div_cpow (s := s) (by linarith) (g v) (pnorm v)).le).hasSum.congr_fun (by simp [size]))
  simp only [c, sub_div, ((Curve.hasSum_powers le sum l).sub a).tsum_eq, ← Complex.exp_add, sub_add_cancel]

end SteinbergRankThree.Analysis.Covers
