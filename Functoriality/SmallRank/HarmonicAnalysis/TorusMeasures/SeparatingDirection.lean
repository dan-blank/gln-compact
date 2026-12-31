import Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Functoriality.SmallRank.NumberFields.RootsOfUnity.MannTheorem
import Functoriality.SmallRank.Statements.SatoTate.GaloisData
import Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Functoriality.SmallRank.Statements.SatoTate.Chambers
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

instance instNeBotUnitAddCircleNhdsWithinOfNatComplSetSingleton : (𝓝[≠] (0 : UnitAddCircle)).NeBot := by
  let u : ℕ → UnitAddCircle := fun k => ((1 / ((k : ℝ) + 1 + 1) : ℝ) : UnitAddCircle)
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1 + 1) : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
          fun k => by simp
      have h1 : Tendsto u atTop (𝓝 ((0 : ℝ) : UnitAddCircle)) :=
        ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp h0
      exact h1
    · intro hk
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hk
      have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1 + 1) := by positivity
      have hq : 1 / ((k : ℝ) + 1 + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      rw [← hm] at hp hq
      simp only [zsmul_eq_mul, mul_one] at hp hq
      have a1 : 0 < m := by exact_mod_cast hp
      have a2 : m < 1 := by exact_mod_cast hq
      omega
  exact hu.neBot

theorem haar_finite_null {s : Set UnitAddCircle} (hs : s.Finite) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) s = 0 := by
  have := Measure.IsAddHaarMeasure.nullSingletonClass (G := UnitAddCircle) AddCircle.haarAddCircle
  exact hs.measure_zero _

theorem four_eq (j : ℤ) (x : UnitAddCircle) :
    fourier j x = ((AddCircle.toCircle x : Circle) : ℂ) ^ j := by
  rw [fourier_apply, AddCircle.toCircle_zsmul]; simp

theorem finite_zeros {ι : Type*} (S : Finset ι) (e : ι → ℤ) (he : Set.InjOn e S) (a : ι → ℂ)
    {k : ι} (hk : k ∈ S) (hak : a k ≠ 0) :
    {x : UnitAddCircle | ∑ i ∈ S, a i * fourier (e i) x = 0}.Finite := by
  let N : ℕ := ∑ i ∈ S, (e i).natAbs
  have hN : ∀ i ∈ S, 0 ≤ e i + N := fun i hi => by
    have : (e i).natAbs ≤ N := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  let P : Polynomial ℂ := ∑ i ∈ S, Polynomial.C (a i) * Polynomial.X ^ (e i + N).toNat
  have hP : P ≠ 0 := by
    intro h0
    have h1 : P.coeff (e k + N).toNat = a k := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i hi hik
        rw [if_neg]
        intro h2
        have := hN i hi
        have := hN k hk
        exact hik (he hi hk (by omega))
      · exact fun h => absurd hk h
    rw [h0] at h1
    exact hak (by simpa using h1.symm)
  have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hinj : Function.Injective fun x : UnitAddCircle => ((AddCircle.toCircle x : Circle) : ℂ) :=
    Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  refine (hfin.preimage hinj.injOn).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  set z : ℂ := ((AddCircle.toCircle x : Circle) : ℂ) with hz
  have hz0 : z ≠ 0 := Circle.coe_ne_zero _
  have : P.eval z = z ^ N * ∑ i ∈ S, a i * fourier (e i) x := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [four_eq, ← hz]
    have h3 : z ^ (e i + N).toNat = z ^ (e i + N) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hN i hi)]
    rw [h3, zpow_add₀ hz0, zpow_natCast]; ring
  rw [this, hx, mul_zero]

def dot (w d : W n) : ℤ := ∑ i, w i * d i

theorem exists_sep (S : Finset (W n)) : ∃ d : W n, Set.InjOn (fun w => dot w d) S := by
  let Pd : W n → Polynomial ℤ := fun δ => ∑ i, Polynomial.C (δ i) * Polynomial.X ^ (i : ℕ)
  have hPd : ∀ δ, δ ≠ 0 → Pd δ ≠ 0 := by
    intro δ hδ h0
    apply hδ
    funext i
    have h1 : (Pd δ).coeff (i : ℕ) = δ i := by
      simp only [Pd, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [if_neg]
        exact fun h => hj (Fin.ext h.symm)
      · simp
    rw [h0] at h1
    simpa using h1.symm
  let D := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let Q : Polynomial ℤ := ∏ p ∈ D, Pd (p.1 - p.2)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    hPd _ (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
  obtain ⟨N, hN⟩ : ∃ N : ℤ, Q.eval N ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Polynomial.funext fun r => by simp [h r])
  refine ⟨fun i => N ^ (i : ℕ), fun w hw w' hw' hww => ?_⟩
  by_contra hne
  have hp : (w, w') ∈ D := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hw, hw'⟩, hne⟩
  rw [Polynomial.eval_prod] at hN
  have h2 := Finset.prod_ne_zero_iff.1 hN _ hp
  apply h2
  simp only [Pd, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 hww

def line (d : W n) (x : UnitAddCircle) : T n := fun i => d i • x

theorem continuous_line (d : W n) : Continuous (line d) :=
  continuous_pi fun _ => continuous_zsmul _

theorem four_prod (s : Finset (Fin n)) (e : Fin n → ℤ) (x : UnitAddCircle) :
    ∏ i ∈ s, fourier (e i) x = fourier (∑ i ∈ s, e i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, fourier_add, ih]

theorem mFourier_line_add (w d : W n) (x : UnitAddCircle) (t : T n) :
    mFourier w (line d x + t) = fourier (dot w d) x * mFourier w t := by
  simp only [mFourier, ContinuousMap.coe_mk, dot, ← four_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, line, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    smul_smul]

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

abbrev LC (n : ℕ) := AddMonoidAlgebra ℂ (W n)
def zc (w : W n) : LC n := AddMonoidAlgebra.single w 1
def evalComplexTorus (t : T n) : LC n →+* ℂ := (AddMonoidAlgebra.lift ℂ ℂ (W n)
  { toFun := fun w => mFourier (Multiplicative.toAdd w) t
    map_one' := by simp [mFourier_zero]
    map_mul' := fun a b => by simp [mFourier_add] }).toRingHom
def toC : IntLaurentPolynomialRing n →+* LC n := AddMonoidAlgebra.mapRingHom (W n) (Int.castRingHom ℂ)

theorem evalComplexTorus_single (t : T n) (w : W n) (c : ℂ) :
    evalComplexTorus t (AddMonoidAlgebra.single w c) = c * mFourier w t := by
  simp [evalComplexTorus]

@[simp] theorem evc_zc_eq_mFourier (t : T n) (w : W n) : evalComplexTorus t (zc w) = mFourier w t := by
  simp [zc, evalComplexTorus_single]

theorem evalComplexTorus_eq_sum (t : T n) (f : LC n) :
    evalComplexTorus t f = ∑ w ∈ f.coeff.support, f.coeff w * mFourier w t := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => evalComplexTorus_single t w _

@[simp] theorem coeff_toComplex (f : IntLaurentPolynomialRing n) (w : W n) : (toC f).coeff w = f.coeff w := by
  simp [toC]

theorem toComplex_ne_zero {f : IntLaurentPolynomialRing n} (hf : f ≠ 0) : toC f ≠ 0 := by
  intro h
  apply hf
  ext w
  have := coeff_toComplex f w
  rw [h] at this
  simpa using this.symm

theorem evalTorus_eq_evalComplexTorus (t : T n) (f : IntLaurentPolynomialRing n) : ev t f = evalComplexTorus t (toC f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single w c =>
    have h1 : (AddMonoidAlgebra.single w c : IntLaurentPolynomialRing n) = c • laurentMonomial₃ w := by simp [laurentMonomial₃]
    have h2 : toC (AddMonoidAlgebra.single w c : IntLaurentPolynomialRing n) = AddMonoidAlgebra.single w (c : ℂ) := by
      simp [toC]
    rw [h2, evalComplexTorus_single, h1, map_zsmul, evalTorus_monomial]; simp

theorem continuous_evalComplexTorus (f : LC n) : Continuous fun t : T n => evalComplexTorus t f := by
  simp only [evalComplexTorus_eq_sum]
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (continuous_mFourier_weight w)

abbrev hc : Measure UnitAddCircle := AddCircle.haarAddCircle

theorem mFourier_apply_ne_zero (w : W n) (t : T n) : mFourier w t ≠ 0 := by
  intro h
  have := norm_evalTorus_monomial t w
  rw [evalTorus_monomial, h] at this
  simp at this

theorem evalComplexTorus_line_add (f : LC n) (d : W n) (x : UnitAddCircle) (t : T n) :
    evalComplexTorus (line d x + t) f =
      ∑ w ∈ f.coeff.support, (f.coeff w * mFourier w t) * fourier (dot w d) x := by
  rw [evalComplexTorus_eq_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [mFourier_line_add]; ring

theorem ae_evalComplexTorus_ne_zero {f : LC n} (hf : f ≠ 0) : ∀ᵐ t ∂dz n, evalComplexTorus t f ≠ 0 := by
  have hZc : IsClosed {t : T n | evalComplexTorus t f = 0} := isClosed_eq (continuous_evalComplexTorus f) continuous_const
  set Z := {t : T n | evalComplexTorus t f = 0} with hZdef
  have hZm : MeasurableSet Z := hZc.measurableSet
  obtain ⟨d, hd⟩ := exists_sep f.coeff.support
  obtain ⟨k, hk⟩ : ∃ k, k ∈ f.coeff.support := by
    by_contra h
    apply hf
    ext w
    by_contra hw
    exact h ⟨w, Finsupp.mem_support_iff.2 hw⟩
  have hnull : ∀ t : T n, hc {x | line d x + t ∈ Z} = 0 := fun t => by
    refine haar_finite_null ((finite_zeros f.coeff.support (fun w => dot w d) hd
      (fun w => f.coeff w * mFourier w t) hk
      (mul_ne_zero (Finsupp.mem_support_iff.1 hk) (mFourier_apply_ne_zero k t))).subset fun x hx => ?_)
    have hx' : evalComplexTorus (line d x + t) f = 0 := hx
    rw [evalComplexTorus_line_add] at hx'
    exact hx'
  let F : UnitAddCircle → T n → ℝ≥0∞ := fun x t => Z.indicator (1 : T n → ℝ≥0∞) (line d x + t)
  have hcont : Continuous fun p : UnitAddCircle × T n => line d p.1 + p.2 :=
    ((continuous_line d).comp continuous_fst).add continuous_snd
  have hF : Measurable (Function.uncurry F) :=
    (measurable_one.indicator hZm).comp hcont.measurable
  have h1 : ∀ x, ∫⁻ t, F x t ∂dz n = dz n Z := fun x => by
    have := (measurePreserving_add_left (dz n) (line d x)).lintegral_comp
      (measurable_one.indicator hZm : Measurable (Z.indicator (1 : T n → ℝ≥0∞)))
    rw [lintegral_indicator_one hZm] at this
    exact this
  have h2 : ∀ t, ∫⁻ x, F x t ∂hc = 0 := fun t => by
    have hm : MeasurableSet {x | line d x + t ∈ Z} :=
      hZm.preimage (((continuous_line d).add continuous_const).measurable)
    have : (fun x => F x t) = Set.indicator {x | line d x + t ∈ Z} 1 := by
      funext x
      simp only [F, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [this, lintegral_indicator_one hm, hnull]
  have h3 := lintegral_lintegral_swap (μ := hc) (ν := dz n) hF.aemeasurable
  simp only [h1, h2, lintegral_const, measure_univ, mul_one] at h3
  exact ae_iff.2 (by simpa [hZdef] using h3)

theorem ev_ne_zero_ae {f : IntLaurentPolynomialRing n} (hf : f ≠ 0) : ∀ᵐ t ∂dz n, ev t f ≠ 0 := by
  simpa only [evalTorus_eq_evalComplexTorus] using ae_evalComplexTorus_ne_zero (toComplex_ne_zero hf)

theorem ev_ae_injective {f g : IntLaurentPolynomialRing n} (h : (fun t => ev t f) =ᵐ[dz n] fun t => ev t g) : f = g := by
  ext w
  have := torusFourierCoeff_congr_ae h w
  rw [fourierCoeff_eval_eq_coeff, fourierCoeff_eval_eq_coeff] at this
  exact_mod_cast this

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentPoleCancellation
variable {n : ℕ}

def Good (f : IntLaurentPolynomialRing n) : Prop := f ≠ 0 ∧ ∀ P : IntLaurentPolynomialRing n, MemLp (fun t => ev t P / ev t f) 2 (dz n) → f ∣ P

theorem good_one : Good (1 : IntLaurentPolynomialRing n) := ⟨one_ne_zero, fun P _ => one_dvd P⟩

theorem Good.mul {f g : IntLaurentPolynomialRing n} (hf : Good f) (hg : Good g) : Good (f * g) := by
  refine ⟨mul_ne_zero hf.1 hg.1, fun P hP => ?_⟩
  have h1 : MemLp (fun t => ev t P / ev t f) 2 (dz n) := by
    refine MemLp.ae_eq ?_ ((memLp_ev g ⊤).mul hP)
    filter_upwards [ev_ne_zero_ae hg.1, ev_ne_zero_ae hf.1] with t ht hs
    simp only [Pi.mul_apply, map_mul]
    field_simp
  obtain ⟨Q, rfl⟩ := hf.2 P h1
  have h2 : MemLp (fun t => ev t Q / ev t g) 2 (dz n) := by
    refine MemLp.ae_eq ?_ hP
    filter_upwards [ev_ne_zero_ae hg.1, ev_ne_zero_ae hf.1] with t ht hs
    simp only [map_mul]
    field_simp
  exact mul_dvd_mul_left f (hg.2 Q h2)

theorem Good.pow {f : IntLaurentPolynomialRing n} (hf : Good f) (K : ℕ) : Good (f ^ K) := by
  induction K with
  | zero => simpa using good_one
  | succ K ih => rw [pow_succ]; exact ih.mul hf

theorem good_del (hD : RootDvdOfSquareIntegrable) : Good (Del n) :=
  Finset.prod_induction _ Good (fun _ _ => Good.mul) good_one fun p hp =>
    have hij := (Finset.mem_offDiag.1 hp).2.2
    ⟨monomial_basisWeight_sub_ne_zero hij, fun P hP => hD n p.1 p.2 P hij hP⟩

theorem lc_one : lc (1 : IntLaurentPolynomialRing n) = 1 := by
  have h := lc_mul (1 : IntLaurentPolynomialRing n) 1
  rw [mul_one] at h
  exact mul_left_cancel₀ (lc_ne_zero (one_ne_zero : (1 : IntLaurentPolynomialRing n) ≠ 0)) (by rw [mul_one]; exact h.symm)

theorem isUnit_lc_sub {i j : Fin n} (hij : i ≠ j) : IsUnit (lc (laurentMonomial₃ (er i) - laurentMonomial₃ (er j))) := by
  have h0 := monomial_basisWeight_sub_ne_zero hij
  have hne := lc_ne_zero h0
  have hv : er i ≠ er j := fun h => hij (basisWeight_injective h)
  rw [lc_eq h0] at hne ⊢
  generalize ofLex (ld (laurentMonomial₃ (er i) - laurentMonomial₃ (er j))) = w at hne ⊢
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_laurentMonomial, coeff_laurentMonomial] at hne ⊢
  rw [Int.isUnit_iff]
  split_ifs at hne ⊢ with h1 h2
  · exact absurd (h1.trans h2.symm) hv
  · simp
  · simp
  · simp at hne

theorem isUnit_lc_del : IsUnit (lc (Del n)) :=
  Finset.prod_induction _ (fun f : IntLaurentPolynomialRing n => IsUnit (lc f))
    (fun a b ha hb => by rw [lc_mul]; exact ha.mul hb) (by rw [lc_one]; exact isUnit_one)
    fun p hp => isUnit_lc_sub (Finset.mem_offDiag.1 hp).2.2

theorem isUnit_lc_pow {f : IntLaurentPolynomialRing n} (hf : IsUnit (lc f)) (m : ℕ) : IsUnit (lc (f ^ m)) := by
  induction m with
  | zero => rw [pow_zero, lc_one]; exact isUnit_one
  | succ m ih => rw [pow_succ, lc_mul]; exact ih.mul hf

theorem coeff_nat_mul (p : ℕ) (x : IntLaurentPolynomialRing n) (w : W n) : ((p : IntLaurentPolynomialRing n) * x).coeff w = p * x.coeff w := by
  rw [← nsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply]
  simp

theorem not_isUnit_lc {p : ℕ} (hp : 2 ≤ p) (x : IntLaurentPolynomialRing n) : ¬ IsUnit (lc ((p : IntLaurentPolynomialRing n) * x)) := by
  intro hu
  have hf : (p : IntLaurentPolynomialRing n) * x ≠ 0 := fun h => by
    rw [h] at hu
    exact hu.ne_zero (lc_eq_zero.2 rfl)
  rw [lc_eq hf, coeff_nat_mul] at hu
  have := isUnit_of_dvd_unit (Dvd.intro _ rfl) hu
  rcases Int.isUnit_iff.1 this with h | h <;> omega

def red (p : ℕ) : IntLaurentPolynomialRing n →+* AddMonoidAlgebra (ZMod p) (W n) :=
  AddMonoidAlgebra.mapRingHom (W n) (Int.castRingHom (ZMod p))

theorem dvd_of_red {p : ℕ} {x : IntLaurentPolynomialRing n} (h : red p x = 0) : (p : IntLaurentPolynomialRing n) ∣ x := by
  rw [eq_sum_smul_laurentMonomial x]
  refine Finset.dvd_sum fun w _ => ?_
  have h1 : ((x.coeff w : ℤ) : ZMod p) = 0 := by
    have := congrArg (fun y => y.coeff w) h
    simpa [red, AddMonoidAlgebra.coeff_mapRingHom] using this
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
  rw [hd]
  exact ⟨d • laurentMonomial₃ w, by
    show (↑p * d) • laurentMonomial₃ w = _
    rw [mul_smul, natCast_zsmul, nsmul_eq_mul]⟩

theorem red_self (p : ℕ) : red p (p : IntLaurentPolynomialRing n) = 0 := by
  rw [map_natCast, ← map_natCast (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (W n))) p,
    ZMod.natCast_self, map_zero]

theorem prime_dvd {p : ℕ} (hp : p.Prime) {a b : IntLaurentPolynomialRing n} (hd : (p : IntLaurentPolynomialRing n) ∣ a * b)
    (hb : ¬ (p : IntLaurentPolynomialRing n) ∣ b) : (p : IntLaurentPolynomialRing n) ∣ a := by
  have := Fact.mk hp
  have h : red p a * red p b = 0 := by
    obtain ⟨c, hc⟩ := hd
    rw [← map_mul, hc, map_mul, red_self, zero_mul]
  rcases mul_eq_zero.1 h with h | h
  · exact dvd_of_red h
  · exact absurd (dvd_of_red h) hb

theorem cancel_N {h : IntLaurentPolynomialRing n} (hh : ∀ p : ℕ, p.Prime → ¬ (p : IntLaurentPolynomialRing n) ∣ h) (N : ℕ) :
    0 < N → ∀ a' F : IntLaurentPolynomialRing n, (N : IntLaurentPolynomialRing n) * F = a' * h → ∃ a, a * h = F := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN a' F e
    by_cases h1 : N = 1
    · subst h1
      exact ⟨a', by simpa using e.symm⟩
    have hp := Nat.minFac_prime h1
    obtain ⟨N', hN'⟩ := Nat.minFac_dvd N
    set p := N.minFac
    have hN0 : 0 < N' := Nat.pos_of_ne_zero fun h => by simp [h] at hN'; omega
    have hlt : N' < N := by
      rw [hN']
      exact lt_mul_of_one_lt_left hN0 hp.one_lt
    have hd : (p : IntLaurentPolynomialRing n) ∣ a' * h := ⟨N' * F, by
      rw [← e]
      conv_lhs => rw [hN']
      push_cast
      ring⟩
    obtain ⟨b, rfl⟩ := prime_dvd hp hd (hh p hp)
    refine ih N' hlt hN0 b F (mul_left_cancel₀ (?_ : (p : IntLaurentPolynomialRing n) ≠ 0) ?_)
    · intro h0
      have := congrArg massHom h0
      rw [map_natCast, map_zero] at this
      exact hp.ne_zero (by exact_mod_cast this)
    · rw [← mul_assoc, ← Nat.cast_mul, ← hN', e, mul_assoc]

variable {R B : Type} [CommRing R] {D : Dat R B}

theorem not_dvd_h (g : Gal D n) {p : ℕ} (hp : p.Prime) : ¬ (p : IntLaurentPolynomialRing n) ∣ g.h := by
  rintro ⟨y, hy⟩
  obtain ⟨M, hl, hv⟩ := (g.lead.and g.vΦ).exists
  rw [hv] at hl
  have hd : (p : IntLaurentPolynomialRing n) ∣ Del n ^ g.m * g.Φ M := by
    rw [g.hΦ M]
    refine Finset.dvd_sum fun s _ => ?_
    rw [hy]
    exact ⟨act s (y * laurentMonomial₃ M), by simp [map_mul, mul_assoc]⟩
  obtain ⟨x, hx⟩ := hd
  have hu : IsUnit (lc (Del n ^ g.m * g.Φ M)) := by
    rw [lc_mul, ((lead_iff _ _).1 hl).2, mul_one]
    exact isUnit_lc_pow isUnit_lc_del _
  rw [hx] at hu
  exact not_isUnit_lc hp.two_le x hu

end LaurentPoleCancellation
open LaurentPoleCancellation

theorem pol : Pol := by
  intro hD R B _ D n g hn hu _ ⟨N, K, P, hN, hP⟩
  have hG := (good_del hD (n := n)).pow K
  have h1 : MemLp (fun t => ev t P / ev t (Del n ^ K)) 2 (dz n) := by
    refine MemLp.ae_eq ?_ (hu.const_mul (N : ℂ))
    filter_upwards [hP, ev_ne_zero_ae hG.1] with t h1 h2
    rw [← h1]
    field_simp
  obtain ⟨a', rfl⟩ := hG.2 P h1
  have hm : Del n ^ g.m ≠ 0 := pow_ne_zero _ Del_ne_zero
  have e : (N : IntLaurentPolynomialRing n) * Del n ^ g.m = a' * g.h := by
    apply ev_ae_injective
    filter_upwards [hP, ev_ne_zero_ae hG.1, ev_ne_zero_ae g.h0] with t h1 h2 h3
    rw [map_mul, map_mul, map_natCast]
    rw [map_mul (ev t) (Del n ^ K) a', Gal.u, mul_assoc] at h1
    apply mul_left_cancel₀ h2
    have h4 : ev t (Del n ^ K) * ((N : ℂ) * ev t (Del n ^ g.m)) =
        (N : ℂ) * (ev t (Del n ^ K) * (ev t (Del n ^ g.m) / ev t g.h)) * ev t g.h := by
      field_simp
    rw [h4, h1]
    ring
  exact cancel_N (fun p hp => not_dvd_h g hp) N hN a' _ e

end SchurFunctorLifts
end
end
