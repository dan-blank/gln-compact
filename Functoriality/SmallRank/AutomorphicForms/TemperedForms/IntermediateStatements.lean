import Functoriality.SmallRank.AutomorphicForms.TemperedForms.Statement
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocallyUniformSeries
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocalBounds
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CentralCharacters
import Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
import Functoriality.SmallRank.LFunctions.LocalFactors.IdealEigenvectors
import Functoriality.SmallRank.LFunctions.LocalFactors.RationalSeries
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FixedComponents
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalProperties
import Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.TrilinearForm
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalTranslates
import Functoriality.SmallRank.RealGroups.HarishChandraXi.UnipotentIntegralBound
import Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GammaFactorGrowth
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.KernelNonvanishing
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.AnnihilatingPolynomials
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SymmetricSquareGammaFactor
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
theorem fac {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} {k : ℕ} (h : (k : ℕ∞) ≤ analyticOrderAt f z) :
    ∃ g, Differentiable ℂ g ∧ ∀ s, f s = (s - z) ^ k * g s := by
  classical
  obtain ⟨g, hg, e⟩ := (natCast_le_analyticOrderAt (hf.analyticAt z)).1 h
  have key : ∀ s, f s = (s - z) ^ k * (if s = z then g z else f s / (s - z) ^ k) := fun s => by
    split_ifs with hs
    · subst hs; exact e.self_of_nhds
    · rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 hs))]
  refine ⟨_, fun s => ?_, key⟩
  by_cases hs : s = z
  · subst hs
    refine hg.differentiableAt.congr_of_eventuallyEq (e.mono fun t ht => ?_)
    beta_reduce
    split_ifs with h'
    · rw [h']
    · rw [ht, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 h'))]
  · refine ((hf s).div (by fun_prop : DifferentiableAt ℂ (fun t => (t - z) ^ k) s)
      (pow_ne_zero _ (sub_ne_zero.2 hs))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs] with t ht using if_neg ht
open SymplecticTransfer.AbstractUnfolding
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
theorem rapid_g {p : ℂ → ℂ} (hp : LocalFactorsTheory.BddStrips p) {A : ℝ} (hA : 0 < A) (ς : ℝ) (N : ℕ) :
    ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → 1 ≤ |s.im| →
      ‖Complex.exp (s ^ 2) * (A : ℂ) ^ s * p s‖ * (1 + |s.im|) ^ N ≤ K := by
  obtain ⟨C, hC⟩ := LocalFactorsTheory.cpow_bdd hA 0 ς
  obtain ⟨B, hB⟩ := hp 0 ς
  refine ⟨Real.exp (ς ^ 2 + N ^ 2) * C * B, fun s h1 h2 _ => ?_⟩
  have c := hC s h1 h2
  have b := hB s h1 h2
  have h3 : (1 + |s.im|) ^ N ≤ Real.exp (N * |s.im|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |s.im|]) _
  have h4 : Real.exp (s ^ 2).re * Real.exp (N * |s.im|) ≤ Real.exp (ς ^ 2 + N ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (s ^ 2).re = s.re ^ 2 - |s.im| ^ 2 := by rw [sq_abs]; simp [sq]
    rw [this]
    nlinarith [sq_nonneg (|s.im| - N / 2), sq_nonneg (N : ℝ)]
  have c0 := (norm_nonneg _).trans c
  rw [norm_mul, norm_mul, Complex.norm_exp]
  calc _ ≤ Real.exp (s ^ 2).re * C * B * Real.exp (N * |s.im|) := by
        have := (norm_nonneg _).trans b
        gcongr
    _ = Real.exp (s ^ 2).re * Real.exp (N * |s.im|) * C * B := by ring
    _ ≤ _ := by
        have := (norm_nonneg _).trans b
        gcongr
theorem rapid_P {p r : ℂ → ℂ} (hp : LocalFactorsTheory.BddStrips p) (hr : Continuous r) {s0 : ℝ} {k : ℕ}
    (e : ∀ s, p s = (s - s0) ^ k * r s) {A : ℝ} (hA : 0 < A) (ς : ℝ) :
    CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid (fun s => Complex.exp (s ^ 2) * (A : ℂ) ^ s * r s) 0 ς := fun N => by
  obtain ⟨K, hK⟩ := rapid_g hp hA ς N
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  obtain ⟨M, -, hM⟩ := LocalFactorsTheory.box_bd (f := fun s => Complex.exp (s ^ 2) * (A : ℂ) ^ s * r s *
    ((1 + |s.im| : ℝ) : ℂ) ^ N) ((((by fun_prop : Continuous _).mul (Continuous.const_cpow continuous_id
      (.inl hA'))).mul hr).mul (by fun_prop)) 0 ς 1
  refine ⟨max K M, fun s h1 h2 => ?_⟩
  rcases le_total 1 |s.im| with h | h
  · refine le_trans ?_ ((hK s h1 h2 h).trans (le_max_left _ _))
    have : 1 ≤ ‖(s - s0) ^ k‖ := by
      rw [norm_pow]; exact one_le_pow₀ (h.trans (by simpa using Complex.abs_im_le_norm (s - s0)))
    simp only [e, norm_mul]
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) this
  · refine le_trans (le_of_eq ?_) ((hM s h1 h2 h).trans (le_max_right _ _))
    rw [norm_mul _ (_ ^ N), norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
theorem dirichlet {ι : Type} {c d : ι → ℂ} {x : ι → ℝ} (hx : ∀ a, 0 < x a) (e : ℂ) {ς : ℝ}
    (h0 : Summable fun a => ‖c a * (x a : ℂ) ^ (((0 : ℝ) : ℂ) + 1 + e) * d a‖)
    (h1 : Summable fun a => ‖c a * (x a : ℂ) ^ ((ς : ℂ) + 1 + e) * d a‖) :
    let U : ℂ → ℂ := fun s => ∑' a, c a * (x a : ℂ) ^ (s + 1 + e) * d a
    ContinuousOn U {s | 0 ≤ s.re ∧ s.re ≤ ς} ∧ DifferentiableOn ℂ U {s | 0 < s.re ∧ s.re < ς} ∧
      ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → ‖U s‖ ≤ K := by
  have b : ∀ a (s : ℂ), 0 ≤ s.re → s.re ≤ ς → ‖c a * (x a : ℂ) ^ (s + 1 + e) * d a‖ ≤
      ‖c a * (x a : ℂ) ^ (((0 : ℝ) : ℂ) + 1 + e) * d a‖ + ‖c a * (x a : ℂ) ^ ((ς : ℂ) + 1 + e) * d a‖ :=
    fun a s s1 s2 => by
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx a), Complex.add_re, Complex.ofReal_re]
      rw [← add_mul, ← mul_add]
      gcongr
      rcases le_total 1 (x a) with h | h
      · exact le_add_of_nonneg_of_le (Real.rpow_pos_of_pos (hx a) _).le
          (Real.rpow_le_rpow_of_exponent_le h (by linarith))
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge (hx a) h (by linarith))
          (Real.rpow_pos_of_pos (hx a) _).le
  have df : ∀ a, Differentiable ℂ fun s => c a * (x a : ℂ) ^ (s + 1 + e) * d a := fun a =>
    ((Differentiable.const_cpow (by fun_prop) (.inl (by exact_mod_cast (hx a).ne'))).const_mul _).mul_const _
  refine ⟨continuousOn_tsum (fun a => (df a).continuous.continuousOn) (h0.add h1) fun a s hs => b a s hs.1 hs.2,
    Complex.differentiableOn_tsum_of_summable_norm (h0.add h1) (fun a => (df a).differentiableOn)
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re
        continuous_const)) fun a s hs => b a s hs.1.le hs.2.le,
    _, fun s s1 s2 => tsum_of_norm_bounded (h0.add h1).hasSum fun a => b a s s1 s2⟩
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F]
def trivSq (v : Pl F) (ι : Type) [Fintype ι] [DecidableEq ι] [Unique ι] : SqInt v ι where
  V := ℂ
  π := 1
  smooth := fun ξ => by simp
  irr := ⟨inferInstance, fun W _ => eq_bot_or_eq_top W⟩
  ip := innerₛₗ ℂ
  ip_pos := fun x hx => by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) x
    have h2 : 0 < ‖x‖ ^ 2 := by positivity
    simpa [← this] using h2
  ip_symm := fun x y => (inner_conj_symm (𝕜 := ℂ) y x).symm
  ip_inv := fun _ _ _ => rfl
  sq := fun x y => by
    have hs : {g : GL ι (Fv F v) | ‖g.val.det‖ = 1} ⊆ IntegralGLSubgroup v ι := fun g hg => by
      have h1 : ‖g.val default default‖ = 1 := by simpa [det_unique] using hg
      have h2 : g.val default default * (g⁻¹).val default default = 1 := by
        have : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have := congrFun (congrFun this default) default
        rwa [mul_apply, Fintype.sum_unique, one_apply_eq] at this
      have h3 := congrArg norm h2
      rw [norm_mul, h1, one_mul, norm_one] at h3
      refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩ <;>
        rw [Subsingleton.elim i default, Subsingleton.elim j default]
      exacts [h1.le, h3.le]
    simp only [MonoidHom.one_apply, Module.End.one_apply, lintegral_const, MeasurableSet.univ,
      Measure.restrict_apply, Set.univ_inter]
    refine ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) ((measure_mono hs).trans_lt ?_)
    rw [haarGL_K]; exact ENNReal.one_lt_top
def trivialBlocks (n : ℕ) : Blocks n := ⟨n, id, monotone_id, Function.surjective_id⟩
instance trivU (n : ℕ) (i : Fin (trivialBlocks n).r) : Unique ((trivialBlocks n).B i) :=
  ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
def trivFam (n : ℕ) (v : Pl F) : Fam n v := ⟨trivialBlocks n, fun _ => trivSq v _⟩
end TemperedForms
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
theorem fac' {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) (z : ℂ) : ∃ (k : ℕ) (g : ℂ → ℂ),
    (k : ℕ∞) = analyticOrderAt f z ∧ Differentiable ℂ g ∧ g z ≠ 0 ∧ ∀ s, f s = (s - z) ^ k * g s := by
  have ne : analyticOrderAt f z ≠ ⊤ := fun h => h0 (funext fun s =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Set.univ)
      (fun x _ => hf.analyticAt x) isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.1 h)
      (Set.mem_univ s))
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 ne
  obtain ⟨g, dg, e⟩ := fac hf hk.le
  refine ⟨k, g, hk, dg, fun h => ?_, e⟩
  obtain ⟨g', dg', e'⟩ := fac dg (z := z) (k := 1) (by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero]
    exact (dg.analyticAt _).analyticOrderAt_ne_zero.2 h)
  have : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f z := (natCast_le_analyticOrderAt (hf.analyticAt z)).2
    ⟨g', dg'.analyticAt z, .of_forall fun s => by rw [e, e', smul_eq_mul]; ring⟩
  rw [← hk, Nat.cast_le] at this
  omega
end TemperedForms
end
end
