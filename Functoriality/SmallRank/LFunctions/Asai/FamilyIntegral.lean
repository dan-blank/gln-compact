import Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Functoriality.SmallRank.LFunctions.Asai.Statement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open RankinSelbergTheory.D (IsSmallAgainstPowers)
open FlickerIntegralFamily
theorem dominatedFamilyContinuation_holds : DominatedFamilyContinuation := by
  intro K _ _ n μ DP μ₁ D₁ Y _ _ _ _ ν _ F Φ z L hn hμ hP hμ₁ hD₁ hL hz Fc Φc Fi Fa hΦ hb
  have : NeZero n := ⟨hn.ne'⟩
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ EqualRankIntegral.gSig
  obtain ⟨c, c0, hc⟩ := RankinSelbergTheory.D.split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ hD₁
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ hμ₁ hD₁).1
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have nc : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  choose α β αi hb using hb
  have m1p : ∀ g : G K n, 0 < m1 g := KirillovKernel.m1_pos
  have m1l : ∀ g : G K n, m1 g ≤ 1 := fun g => min_le_left _ _
  have β0 : ∀ k y, 0 ≤ β k y := fun k y => by
    have := (norm_nonneg _).trans ((hb k y).1 1)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (pow_pos (m1p 1) k)
  have Fn : ∀ k y g, ‖F y g‖ ≤ β k y := fun k y g =>
    ((hb k y).1 g).trans (mul_le_of_le_one_right (β0 k y) (pow_le_one₀ (m1p g).le (m1l g)))
  have Fcy : ∀ y, Continuous (F y) := fun y => Fc.comp (continuous_const.prodMk continuous_id)
  have Fb : ∀ y, ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers (F y) r M := fun y r r0 => ⟨_, growthBound_of_norm_le_pow (hb ⌈r⌉₊ y).1 r0 (Nat.le_ceil r)⟩
  let H := fun y s => CompletedFlickerIntegral D₁ μ₁ c (F y) (Φ y) z s
  have He : ∀ y s, 1 < s.re → H y s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂μ :=
    fun y s hs => HH_eq_mul_integral hD hc fin hP (Fcy y) (Fi y) hz (Fa y) (Fb y) (Fn 0 y) (hΦ y).1 (hΦ y).2 hs
  have cn : ∀ s : ℂ, Continuous fun p : Y × G K n => F p.1 p.2 * (Φ p.1 (lr p.2) * (ad p.2 : ℂ) ^ s) := fun s =>
    Fc.mul ((Φc.comp (continuous_fst.prodMk (C2.lr_cont.comp continuous_snd))).mul ((EqualRankIntegral.ad_cpow_cont s).comp continuous_snd))
  have hm : ∀ s : ℂ, 1 < s.re → Measurable fun y => H y s := fun s hs => by
    have e : (fun y => H y s) = fun y => (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂μ :=
      funext fun y => He y s hs
    rw [e]
    exact (StronglyMeasurable.integral_prod_right (f := fun y g => F y g * (Φ y (lr g) * (ad g : ℂ) ^ s))
      (cn s).stronglyMeasurable).measurable.const_mul _
  have fub : ∀ s : ℂ, 1 < s.re → Integrable (fun p : Y × G K n => F p.1 p.2 * (Φ p.1 (lr p.2) * (ad p.2 : ℂ) ^ s))
      (ν.prod (μ.restrict DP)) := fun s hs => by
    obtain ⟨N, hN⟩ := KirillovKernel.fin_int hP hL hs
    have m : Measurable fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ)) :=
      (KirillovKernel.measurable_mF N).mul ((Complex.measurable_ofReal.comp (C2.wt_meas L N)).mul (EqualRankIntegral.ad_cpow_cont _).measurable)
    have i : Integrable (fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ))) (μ.restrict DP) :=
      ⟨m.aestronglyMeasurable, hN⟩
    refine ((αi N).mul_prod i.norm).mono' (cn s).aestronglyMeasurable (.of_forall fun p => ?_)
    have a := (hb N p.1).1 p.2
    have b := (hb N p.1).2.1.le (lr p.2)
    have a0 : 0 ≤ ad p.2 ^ s.re := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos p.2) _).le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, KirillovKernel.norm_mF_eq_pow, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _),
      EqualRankIntegral.norm_cpow_ad, EqualRankIntegral.norm_cpow_ad, Complex.ofReal_re]
    calc _ ≤ (β N p.1 * m1 p.2 ^ N) * ((α N p.1 * wt L N (lr p.2)) * ad p.2 ^ s.re) :=
          mul_le_mul a (mul_le_mul_of_nonneg_right b a0) (mul_nonneg (norm_nonneg _) a0) ((norm_nonneg _).trans a)
      _ = _ := by ring
  have hbd : ∀ a b : ℝ, ∃ (g : Y → ℝ) (P : ℂ → ℝ), Integrable g ν ∧ (∀ y, 0 ≤ g y) ∧ Continuous P ∧
      ∀ y (s : ℂ), a ≤ s.re → s.re ≤ b → ‖H y s‖ ≤ g y * P s := fun a b => by
    obtain ⟨k, hk⟩ := exists_nat_ge (nd K (Fin n) * (|a| + |b| + 1) + 2)
    have a0 := abs_nonneg a; have a1 := neg_abs_le a; have b0 := abs_nonneg b; have b1 := le_abs_self b
    refine ⟨fun y => β k y * α k y, fun s => ((c : ℝ) * μ₁.real D₁) * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * (2 * cT K (Fin n) k * L ^ (k : ℝ)) + 1),
      αi k, fun y => mul_nonneg (β0 k y) (hb k y).2.1.nonneg, by fun_prop, fun y s h1 h2 =>
      norm_HH_le fin hL ?_ (hb k y).2.1 (hb k y).2.2 (growthBound_of_norm_le_pow (hb k y).1 k.cast_nonneg le_rfl) (Fn k y) hz ?_ ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  refine ⟨fun s => ∫ y, H y s ∂ν, EqualRankIntegral.int_ent (fun y => differentiable_HH fin (Fcy y) hz (Fb y) (hΦ y).1) hm hbd, fun s hs => ?_, fun h0 => ?_⟩
  · have ii := fub s hs
    have e : ∀ g, (∫ y, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂ν) = (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s := fun g => by
      rw [← integral_mul_const]; simp only [mul_assoc]
    constructor
    · refine ii.swap.integral_prod_left.congr (Eventually.of_forall fun g => ?_)
      exact e g
    · show ∫ y, H y s ∂ν = _
      rw [integral_congr_ae (.of_forall fun y => He y s hs), integral_const_mul,
        integral_integral_swap (f := fun y g => F y g * (Φ y (lr g) * (ad g : ℂ) ^ s)) ii]
      congr 1
      exact integral_congr_ae (.of_forall e)
  · show ∫ y, H y _ ∂ν = 0
    have e : (nd K (Fin n) : ℂ) * ((1 - z / nd K (Fin n)) - 1) + z = 0 := by field_simp; ring
    have : ∀ y, H y (1 - z / nd K (Fin n)) = 0 := fun y => by
      simp only [H, FlickerIntegralFamily.CompletedFlickerIntegral, e, zero_mul, h0 y, mul_zero, add_zero]
    simp [this]
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg WeilRepresentationPresentation SymplecticTransfer.LB Jac CMBaseChange.AsaiIntegralAuxiliary
section ring
variable {A : Type} [CommRing A] {a b k n : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
theorem blockEmbedding_inl_inl (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inl i)) (σ (.inl j)) = g.val i j := by
  simp [BlockEmbedding]
theorem blockEmbedding_inr_inr (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inr i)) (σ (.inr j)) = g'.val i j := by
  simp [BlockEmbedding]
theorem J_lr (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inl i)) (σ (.inr j)) = 0 := by
  simp [BlockEmbedding]
theorem blockEmbedding_inr_inl (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inr i)) (σ (.inl j)) = 0 := by
  simp [BlockEmbedding]
def IsLowerTriangularGL₂ (x : GL (Fin n) A) : Prop := ∀ i j, i < j → x.val i j = 0
theorem IsLowerTriangularGL₂.mul {x y : GL (Fin n) A} (hx : IsLowerTriangularGL₂ x) (hy : IsLowerTriangularGL₂ y) : IsLowerTriangularGL₂ (x * y) := fun i j l => by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases e : r < j
  · rw [hy r j e, mul_zero]
  · rw [hx i r (lt_of_lt_of_le l (not_lt.1 e)), zero_mul]
theorem IsLowerTriangularGL₂.inv {x : GL (Fin n) A} (hx : IsLowerTriangularGL₂ x) : IsLowerTriangularGL₂ x⁻¹ := fun i j l => by
  have _i := x.invertible
  have B : BlockTriangular x.val OrderDual.toDual := fun p q e => hx _ _ e
  have := blockTriangular_inv_of_blockTriangular B
  rw [coe_units_inv]
  exact this l
end ring
section field
variable {A : Type} [Field A] {a b k n : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
def sg : Fin k → Aˣ := fun i => Sum.elim (fun _ => 1) (fun _ => -1) (σ.symm i)
theorem dJ (g : GL (Fin a) A) (g' : GL (Fin b) A) : dg (sg σ) * BlockEmbedding σ g g' * (dg (sg σ))⁻¹ = BlockEmbedding σ g g' :=
  Units.ext (Matrix.ext fun i j => by
    rw [diagonalGL_conj_val₂]
    obtain ⟨x, rfl⟩ := σ.surjective i
    obtain ⟨y, rfl⟩ := σ.surjective j
    rcases x with x | x <;> rcases y with y | y <;> simp [sg, blockEmbedding_inl_inl, J_lr, blockEmbedding_inr_inl, blockEmbedding_inr_inr])
end field
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
end
end
