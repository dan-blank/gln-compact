import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Functoriality.SmallRank.LFunctions.ConverseTheorem.Convergence
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Functoriality.SmallRank.LFunctions.ConverseTheorem.IwasawaForm
import Functoriality.SmallRank.LFunctions.ConverseTheorem.ArchimedeanIntegral
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem fd_bd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) (m : ℕ) : ∀ (φ : E → ℂ) (a : E) (B : ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ τ : ℝ, 0 ≤ τ → τ ≤ m → ‖iteratedFDeriv ℝ m φ (a + τ • u)‖ ≤ B) →
    ‖(fwdDiff u)^[m] φ a‖ ≤ B * ‖u‖ ^ m := by
  induction m with
  | zero => intro φ a B _ h; simpa using h 0 le_rfl (by simp)
  | succ m ih =>
    intro φ a B hφ h
    have c1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => φ (x + u) := hφ.comp (contDiff_id.add contDiff_const)
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    refine ih _ a _ (c1.sub hφ) fun τ t0 t1 => ?_
    have e : iteratedFDeriv ℝ m (fwdDiff u φ) (a + τ • u) =
        iteratedFDeriv ℝ m φ (a + τ • u + u) - iteratedFDeriv ℝ m φ (a + τ • u) := by
      rw [← iteratedFDeriv_comp_add_right (a := u) (x := a + τ • u), ← iteratedFDeriv_sub_apply (c1.contDiffAt.of_le (by exact_mod_cast le_top))
        (hφ.contDiffAt.of_le (by exact_mod_cast le_top))]
      rfl
    rw [e]
    have d : Differentiable ℝ (iteratedFDeriv ℝ m φ) := hφ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)
    have := (convex_segment (a + τ • u) (a + τ • u + u)).norm_image_sub_le_of_norm_fderiv_le (C := B) (fun x _ => d x)
      (fun x hx => by
        rw [segment_eq_image'] at hx
        obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hx
        rw [norm_fderiv_iteratedFDeriv]
        have := h (τ + s) (by linarith) (by push_cast; linarith)
        convert this using 3
        simp [add_smul, add_assoc]) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    simpa using this
structure Nil (c : ℝ) (Λ : AdelicRowVector K ι → AdelicRowVector K ι) : Prop where
  cont : Continuous Λ
  sq : ∀ (x : AdeleRingProduct K) p, Λ (p - x • Λ p) = Λ p
  nrm : ∀ p, ‖inf (Λ p)‖ ≤ c * ‖inf p‖
  lev : ∀ L p, Lev L p → Lev L (Λ p)
def DD (Λ : AdelicRowVector K ι → AdelicRowVector K ι) (x : AdeleRingProduct K) (Ψ : AdelicRowVector K ι → ℂ) (p : AdelicRowVector K ι) : ℂ := Ψ (p - x • Λ p) - Ψ p
theorem finiteDifference_eq {c Λ} (h : Nil (K := K) (ι := ι) c Λ) (ξ : ArchimedeanCompletionProduct K) (Φ : AdelicRowVector K ι → ℂ) (p : AdelicRowVector K ι) (k : ℕ) : ∀ q, Λ q = Λ p → RankinSelbergTheory.fin q = RankinSelbergTheory.fin p →
    (DD Λ (ξ, 0))^[k] Φ q = (fwdDiff (-(ξ • inf (Λ p))))^[k] (fun a => Φ (jn a (RankinSelbergTheory.fin p))) (inf q) := by
  induction k with
  | zero => intro q _ e; simp only [Function.iterate_zero, id, ← e]; rfl
  | succ k ih =>
    intro q e1 e2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', DD, fwdDiff, ih q e1 e2, ih _ ((h.sq _ _).trans e1) (by
      rw [← e2]; funext i; simp [RankinSelbergTheory.fin])]
    congr 1
    rw [e1]; refine congrArg _ ?_; funext i; simp [inf, sub_eq_add_neg]
theorem DD_bound_of_nil {c Λ} (h : Nil (K := K) (ι := ι) c Λ) (c0 : 0 ≤ c) {L m N : ℕ} {M : ℝ} {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsSchwartzBruhatWithBounds L m (N + m) M Φ)
    {ξ : ArchimedeanCompletionProduct K} (hξ : m * (‖ξ‖ * c) ≤ 1 / 2) {k : ℕ} (hk : k ≤ m) :
    Bd L N (M * 2 ^ (N + m) * (‖ξ‖ * c) ^ k) ((DD Λ (ξ, 0))^[k] Φ) := fun p => by
  rw [finiteDifference_eq h ξ Φ p k p rfl rfl]
  have M0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hΦ.2.2.2 0 m.zero_le 0 0)
    simpa using this
  constructor
  · set a := inf p
    have a0 := norm_nonneg a
    have hu : ‖-(ξ • inf (Λ p))‖ ≤ ‖ξ‖ * c * ‖a‖ := by
      rw [norm_neg, mul_assoc]
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h.nrm p) (norm_nonneg _))
    generalize -(ξ • inf (Λ p)) = u at hu
    have x0 : 0 ≤ ‖ξ‖ * c := by positivity
    generalize ‖ξ‖ * c = x at *
    refine (fd_bd u k _ a (M * ((1 + ‖a‖) / 2) ^ (-((N + m : ℕ) : ℝ))) (hΦ.2.2.1 _) fun τ t0 t1 => ?_).trans ?_
    · refine (hΦ.2.2.2 k hk _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (Nat.cast_nonneg _))) M0)
      have h1 : ‖a‖ ≤ ‖a + τ • u‖ + ‖τ • u‖ := by simpa using norm_sub_le (a + τ • u) (τ • u)
      have h2 : ‖τ • u‖ ≤ m * (x * ‖a‖) := by
        rw [norm_smul, Real.norm_of_nonneg t0]
        exact mul_le_mul (t1.trans (by exact_mod_cast hk)) hu (norm_nonneg _) (by positivity)
      nlinarith
    · have h3 : ‖u‖ ^ k ≤ x ^ k * (1 + ‖a‖) ^ m := by
        calc ‖u‖ ^ k ≤ (x * (1 + ‖a‖)) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by nlinarith) _
          _ ≤ _ := by rw [mul_pow]; gcongr; linarith
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, div_pow, pow_add]
      field_simp
  · intro e
    by_contra l
    refine e ?_
    have : (fun a => Φ (jn a (RankinSelbergTheory.fin p))) = 0 := funext fun a => by
      by_contra z
      exact l (hΦ.1 (jn a (RankinSelbergTheory.fin p)) z)
    rw [this]
    clear e this hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, show fwdDiff (-(ξ • inf (Λ p))) (0 : ArchimedeanRowVector K ι → ℂ) = 0 from funext fun _ => by simp [fwdDiff]]; exact ih
theorem ex_xi {α : ArchimedeanCompletionProduct K} (h : α ≠ 0) : ∃ ξ : ArchimedeanCompletionProduct K, ‖ξ‖ * ‖α‖ ≤ 1 ∧ trI (α * ξ) = 1 / 2 := by
  have n0 := norm_pos_iff.2 h
  have h1 : ∀ w, 0 ≤ (α * star α).1 w := fun w => by simp [mul_self_nonneg]
  have e2 : ∀ w, ((α * star α).2 w).re = ‖α.2 w‖ ^ 2 := fun w => by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
  have s1 : 0 ≤ ∑ w, (α * star α).1 w := Finset.sum_nonneg fun w _ => h1 w
  have h2 : ∀ w, 0 ≤ 2 * ((α * star α).2 w).re := fun w => by rw [e2]; positivity
  have s2 : 0 ≤ ∑ w, 2 * ((α * star α).2 w).re := Finset.sum_nonneg fun w _ => h2 w
  have t : ‖α‖ ≤ √(trI (α * star α)) := by
    refine max_le ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => Real.le_sqrt_of_sq_le ?_)
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => Real.le_sqrt_of_sq_le ?_)
    · have := Finset.single_le_sum (fun w _ => h1 w) (Finset.mem_univ w)
      have e : (α * star α).1 w = ‖α.1 w‖ ^ 2 := by simp [sq]
      unfold trI; linarith
    · have := Finset.single_le_sum (fun w _ => h2 w) (Finset.mem_univ w)
      rw [e2] at this
      unfold trI; nlinarith [sq_nonneg ‖α.2 w‖]
  have t2 : ‖α‖ ^ 2 ≤ trI (α * star α) := (Real.le_sqrt n0.le (add_nonneg s1 s2)).1 t
  have t0 : 0 < trI (α * star α) := lt_of_lt_of_le (by positivity) t2
  refine ⟨(2 * trI (α * star α))⁻¹ • star α, ?_, ?_⟩
  · rw [norm_smul, norm_star, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  · rw [mul_smul_comm]
    refine (RankinSelbergTheory.D.trL.map_smul _ _).trans ?_
    show _ * trI _ = _
    field_simp
structure Fn (L N : ℕ) (Θ : ℝ) (ℓ : (AdelicRowVector K ι → ℂ) → ℂ) : Prop where
  sub : ∀ Ψ Ψ' C C', Continuous Ψ → Continuous Ψ' → Bd L N C Ψ → Bd L N C' Ψ' → ℓ (Ψ - Ψ') = ℓ Ψ - ℓ Ψ'
  bd : ∀ Ψ C, Continuous Ψ → Bd L N C Ψ → ‖ℓ Ψ‖ ≤ C * Θ
def cO (c : ℝ) (m N : ℕ) : ℝ := 2 ^ (N + m) * (c ^ m + (2 + 2 * m * c) ^ m)
theorem osc {c Λ} (h : Nil (K := K) (ι := ι) c Λ) (c0 : 0 ≤ c) {L m N : ℕ} {M Θ : ℝ} {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsSchwartzBruhatWithBounds L m (N + m) M Φ)
    (hc : Continuous Φ) {ℓ} (hl : Fn L N Θ ℓ) (Θ0 : 0 ≤ Θ) {α : AdeleRingProduct K}
    (he : ∀ Ψ x, ℓ (fun p => Ψ (p - x • Λ p)) = χK K (α * x) * ℓ Ψ) :
    ‖ℓ Φ‖ * (1 + ‖α.1‖) ^ m ≤ cO c m N * (M * Θ) := by
  have b0 := DD_bound_of_nil h c0 hΦ (ξ := 0) (by simp) m.zero_le
  have M0 : 0 ≤ M := by
    have := b0.nonneg
    rw [pow_zero, mul_one] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have r0 := norm_nonneg α.1
  by_cases s : ‖α.1‖ ≤ 1 + 2 * m * c
  · have := hl.bd _ _ hc b0
    calc _ ≤ M * 2 ^ (N + m) * (‖(0 : ArchimedeanCompletionProduct K)‖ * c) ^ 0 * Θ * (2 + 2 * m * c) ^ m :=
          mul_le_mul this (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) ((norm_nonneg _).trans this)
      _ = 2 ^ (N + m) * (2 + 2 * m * c) ^ m * (M * Θ) := by ring
      _ ≤ _ := by unfold cO; gcongr; exact le_add_of_nonneg_left (by positivity)
  push Not at s
  have mc : 0 ≤ 2 * m * c := by positivity
  obtain ⟨ξ, x1, x2⟩ := ex_xi (K := K) (α := α.1) (norm_pos_iff.1 (by linarith))
  have x0 := norm_nonneg ξ
  have hξ : m * (‖ξ‖ * c) ≤ 1 / 2 := by nlinarith
  have χ1 : χK K (α * (ξ, 0)) = -1 := by
    rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap]
    simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, x2, AddChar.map_zero_eq_one, Circle.coe_exp]
    rw [show (((2 * Real.pi * (1 / 2) : ℝ) : ℂ)) = Real.pi by push_cast; ring, Complex.exp_pi_mul_I]; simp
  have cS : Continuous fun p : AdelicRowVector K ι => p - ((ξ, 0) : AdeleRingProduct K) • Λ p := by
    have := h.cont
    fun_prop
  have k : ∀ k ≤ m, Continuous ((DD Λ (ξ, 0))^[k] Φ) ∧ ℓ ((DD Λ (ξ, 0))^[k] Φ) = (-2) ^ k * ℓ Φ := fun k => by
    induction k with
    | zero => intro _; exact ⟨hc, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b⟩ := ih (by omega)
      have b1 := DD_bound_of_nil h c0 hΦ hξ hk
      have b2 := DD_bound_of_nil h c0 hΦ hξ (show k ≤ m by omega)
      rw [Function.iterate_succ_apply'] at b1 ⊢
      generalize (DD Λ (ξ, 0))^[k] Φ = Ψ at *
      have b3 := b1.add b2
      rw [show DD Λ (ξ, 0) Ψ + Ψ = fun p => Ψ (p - ((ξ, 0) : AdeleRingProduct K) • Λ p) from funext fun p => by simp [DD]] at b3
      refine ⟨(a.comp cS).sub a, (hl.sub _ _ _ _ (a.comp cS) a b3 b2).trans ?_⟩
      rw [show ℓ (Ψ ∘ fun p => p - ((ξ, 0) : AdeleRingProduct K) • Λ p) = _ from he Ψ _, χ1, b]; ring
  have := hl.bd _ _ (k m le_rfl).1 (DD_bound_of_nil h c0 hΦ hξ le_rfl)
  rw [(k m le_rfl).2, norm_mul, norm_pow, norm_neg, Complex.norm_two] at this
  calc _ ≤ ‖ℓ Φ‖ * (2 * ‖α.1‖) ^ m := by gcongr; linarith
    _ = 2 ^ m * ‖ℓ Φ‖ * ‖α.1‖ ^ m := by ring
    _ ≤ M * 2 ^ (N + m) * (‖ξ‖ * c) ^ m * Θ * ‖α.1‖ ^ m := by gcongr
    _ = 2 ^ (N + m) * (c ^ m * (‖ξ‖ * ‖α.1‖) ^ m) * (M * Θ) := by ring
    _ ≤ _ := by
      unfold cO; gcongr
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) x1)).trans (le_add_of_nonneg_right (by positivity))
theorem oscillation_bound_finite_difference {c Λ} (h : Nil (K := K) (ι := ι) c Λ) {L m N : ℕ} {M : ℝ} {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsSchwartzBruhatWithBounds L m N M Φ)
    {ℓ : (AdelicRowVector K ι → ℂ) → ℂ} {α : AdeleRingProduct K} (he : ∀ Ψ x, ℓ (fun p => Ψ (p - x • Λ p)) = χK K (α * x) * ℓ Ψ) (ne : ℓ Φ ≠ 0) :
    ∀ u ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (u * ((L : FiniteAdeles₄ K) * (L : FiniteAdeles₄ K) * α.2)) = 1 := fun u hu => by
  have key : ∀ (u : FiniteAdeles₄ K) p, u ∈ IntegralFiniteAdeles₃ K → Lev L p → Φ (p - ((0, (L : FiniteAdeles₄ K) * L * u) : AdeleRingProduct K) • Λ p) = Φ p := fun u p hu l => by
    have := hΦ.2.1 (inf p) (RankinSelbergTheory.fin p) (fun i => -(u * (L * (Λ p i).2))) fun i => neg_mem (mul_mem hu (h.lev L p l i))
    refine Eq.trans (congrArg Φ ?_) this
    funext i
    refine Prod.ext (by simp [jn, inf]) ?_
    simp [jn, RankinSelbergTheory.fin]; ring
  have e : (fun p => Φ (p - ((0, (L : FiniteAdeles₄ K) * L * u) : AdeleRingProduct K) • Λ p)) = Φ := funext fun p => by
    by_cases l : Lev L p
    · exact key u p hu l
    by_cases l' : Lev L (p - ((0, (L : FiniteAdeles₄ K) * L * u) : AdeleRingProduct K) • Λ p)
    · have := key (-u) _ (neg_mem hu) l'
      rw [h.sq] at this
      rw [← this]; congr 1
      funext i
      refine Prod.ext (by simp) (by simp)
    · rw [not_not.1 (_root_.mt (hΦ.1 _) l), not_not.1 (_root_.mt (hΦ.1 _) l')]
  have := he Φ (0, (L : FiniteAdeles₄ K) * L * u)
  rw [e, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap] at this
  have t := mul_right_cancel₀ ne ((one_mul _).trans this)
  simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, show trI (0 : ArchimedeanCompletionProduct K) = 0 by simp [trI], Circle.exp_zero, Circle.coe_one, one_mul] at t
  rw [show u * ((L : FiniteAdeles₄ K) * L * α.2) = α.2 * (L * L * u) by ring]
  exact Circle.ext t.symm
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA mem_adelicColumnRadical)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K]
variable {j : ℕ}
abbrev AdelicMatrix₂ (K : Type) [Field K] [NumberField K] (j : ℕ) := Matrix (Fin j) (Fin j) (AdeleRingProduct K)
def ArchimedeanEntriesBounded (h : ℝ) (Y : AdelicMatrix₂ K j) : Prop := ∀ a b, ‖(Y a b).1‖ ≤ h
def EF (D : ℕ) (Y : AdelicMatrix₂ K j) : Prop := ∀ a b, (D : FiniteAdeles₄ K) * (Y a b).2 ∈ IntegralFiniteAdeles₃ K
theorem ArchimedeanEntriesBounded.mul {h h'} {Y Y' : AdelicMatrix₂ K j} (a : ArchimedeanEntriesBounded h Y) (b : ArchimedeanEntriesBounded h' Y') : ArchimedeanEntriesBounded (j * (h * h')) (Y * Y') := fun r s => by
  have e : ((Y * Y') r s).1 = ∑ l, (Y r l).1 * (Y' l s).1 := map_sum (RingHom.fst _ _) _ _
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => h * h') fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (a _ _) (b _ _) (norm_nonneg _) ((norm_nonneg _).trans (a r l)))).trans (by simp))
theorem EF.mul {D D'} {Y Y' : AdelicMatrix₂ K j} (a : EF D Y) (b : EF D' Y') : EF (D * D') (Y * Y') := fun r s => by
  have e : ((Y * Y') r s).2 = ∑ l, (Y r l).2 * (Y' l s).2 := map_sum (RingHom.snd _ _) _ _
  rw [e, Finset.mul_sum]
  refine sum_mem fun l _ => ?_
  convert mul_mem (a r l) (b l s) using 1
  push_cast; ring
theorem archimedeanEntryBound_norm_inf_mk (Y : AdelicMatrix₂ K j) (v w) : ArchimedeanEntriesBounded ‖inf (mk Y v w)‖ Y := fun a b => norm_le_pi_norm (inf (mk Y v w)) (.inl (a, b))
theorem ArchimedeanEntriesBounded.le {h} {Y : AdelicMatrix₂ K j} (a : ArchimedeanEntriesBounded h Y) (h0 : 0 ≤ h) : ‖inf (mk Y 0 0)‖ ≤ h :=
  (pi_norm_le_iff_of_nonneg h0).2 fun i => by
    rcases i with ⟨r, s⟩ | r | r
    · exact a r s
    all_goals simpa [inf, mk] using h0
theorem hasFiniteDenominator_of_level_mk {L} {Y : AdelicMatrix₂ K j} {v w} (h : Lev L (mk Y v w)) : EF L Y := fun a b => h (.inl (a, b))
theorem EF.lev {L} {Y : AdelicMatrix₂ K j} (h : EF L Y) : Lev L (mk Y 0 0) := fun i => by
  rcases i with ⟨r, s⟩ | r | r
  · exact h r s
  all_goals simp [mk, zero_mem]
theorem archimedeanEntryBound_height (g : G K j) : ArchimedeanEntriesBounded (hI g) (adelicMatrixHom₂ g) := fun a b => by
  have := UnitaryConverseTheorem.Cp.C4.norm_entry_le_nI g a b
  have h2 : 0 ≤ nI g⁻¹ := norm_nonneg _
  exact this.trans (by unfold hI; linarith)
def w0 (L N : ℕ) (Y : AdelicMatrix₂ K j) : ℝ := wt L N (mk Y 0 0)
def pt (z y : G K j) (a : GL (Fin j) K) : AdelicMatrix₂ K j := adelicMatrixHom₂ (z⁻¹ * rationalToAdelicGL₄ K _ a * iT y)
theorem theta {Ω : Set (GF K j)} (hΩ : IsCompact Ω) {L N : ℕ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex j) < N) :
    ∃ u : GL (Fin j) K → ℝ, Summable u ∧ (∀ a, 0 ≤ u a) ∧ ∀ g g' : G K j, g.2 ∈ Ω → g'.2 ∈ Ω → ∀ a,
      w0 L N (pt g g' a) ≤ (hI g * hI g') ^ N * u a := by
  obtain ⟨D, D0, hD⟩ := UnitaryConverseTheorem.Cp.C4.exD hΩ
  have s := (RankinSelbergTheory.wt_sum (K := K) (ι := MatrixRowColumnIndex j) (N := D * L * D) (by positivity) hN).comp_injective
    (i := fun a : GL (Fin j) K => mk a.val 0 0) fun a b e => Units.ext (Matrix.ext fun r s => congrFun e (.inl (r, s)))
  refine ⟨_, s.mul_left ((1 + j * j : ℝ) ^ N), fun a => mul_nonneg (by positivity) (RankinSelbergTheory.wt_nonneg _ _ _), fun g g' h h' a => ?_⟩
  have e : adelicMatrixHom₂ g * pt g g' a * (adelicMatrixHom₂ g')ᵀ = adelicMatrixHom₂ (rationalToAdelicGL₄ K _ a) := by
    have : (adelicMatrixHom₂ g')ᵀ = adelicMatrixHom₂ (iT g')⁻¹ := by rw [← RankinSelbergTheory.adelicInvTranspose_inv, RankinSelbergTheory.vG_iT_eq_transpose, inv_inv]
    rw [pt, this, ← map_mul, ← map_mul]; congr 1; group
  have e2 : rv (mk a.val 0 0) = mk (adelicMatrixHom₂ (rationalToAdelicGL₄ K _ a)) 0 0 := funext fun i => by
    rcases i with ⟨r, s⟩ | r | r
    · rfl
    all_goals simp [rv, mk]
  have g1 := UnitaryConverseTheorem.Cp.C4.one_le_hI g
  have g2 := UnitaryConverseTheorem.Cp.C4.one_le_hI g'
  simp only [Function.comp, e2, ← e, w0]
  generalize pt g g' a = Y
  by_cases l : Lev L (mk Y 0 0)
  swap
  · rw [wt, if_neg l]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (RankinSelbergTheory.wt_nonneg _ _ _))
  have l2 := (EF.mul (EF.mul (Y := adelicMatrixHom₂ g) (fun a b => (hD _ h a b).1) (hasFiniteDenominator_of_level_mk l)) (Y' := (adelicMatrixHom₂ g')ᵀ) fun a b => (hD _ h' b a).1).lev
  have n2 := (((archimedeanEntryBound_height g).mul (archimedeanEntryBound_norm_inf_mk Y 0 0)).mul (Y' := (adelicMatrixHom₂ g')ᵀ) fun a b => archimedeanEntryBound_height g' b a).le (by positivity)
  rw [wt, wt, if_pos l, if_pos l2, ← mul_assoc, ← mul_pow]
  have x0 := norm_nonneg (inf (mk Y 0 0))
  have y0 := norm_nonneg (inf (mk (adelicMatrixHom₂ g * Y * (adelicMatrixHom₂ g')ᵀ) 0 0))
  generalize ‖inf (mk Y 0 0)‖ = x at *
  generalize ‖inf (mk (adelicMatrixHom₂ g * Y * (adelicMatrixHom₂ g')ᵀ) 0 0)‖ = y at *
  have g3 : 1 ≤ hI g * hI g' := one_le_mul_of_one_le_of_one_le g1 g2
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have : (j : ℝ) * (j * (hI g * x) * hI g') = j * j * x * (hI g * hI g') := by ring
  rw [this] at n2
  generalize hI g * hI g' = H at *
  have j0 : (0 : ℝ) ≤ j * j := by positivity
  generalize (j : ℝ) * j = J at *
  nlinarith [mul_nonneg x0 (zero_le_one.trans g3), mul_nonneg j0 (zero_le_one.trans g3)]
abbrev Fa (K : Type) [Field K] [NumberField K] (j : ℕ) := GL (Fin j) K → AdelicMatrix₂ K j → ℂ
def RationalSumKernel (f : Fa K j) (z y : G K j) : ℂ := ∑' a, f a (pt z y a)
def Ok (L N : ℕ) (C : ℝ) (f : Fa K j) : Prop := (∀ a, Continuous (f a)) ∧ 0 ≤ C ∧ ∀ a Y, ‖f a Y‖ ≤ C * w0 L N Y
def Inv (f : Fa K j) : Prop := ∀ γ, UniT γ → ∀ a, f (γ * a) = f a ∧ f (a * RankinSelbergTheory.rationalInverseTranspose γ) = f a
section
variable {L N : ℕ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex j) < N) {C C' : ℝ} {f f' : Fa K j}
include L0 hN
theorem Ok.sum (h : Ok L N C f) (z y) : Summable fun a => f a (pt z y a) := by
  obtain ⟨u, s, -, b⟩ := theta (isCompact_singleton.insert z.2) L0 hN (Ω := {z.2, y.2})
  exact .of_norm_bounded ((s.mul_left _).mul_left C) fun a => (h.2.2 _ _).trans
    (mul_le_mul_of_nonneg_left (b z y (by simp) (by simp) a) h.2.1)
theorem Ok.cont (h : Ok L N C f) : Continuous fun p : G K j × G K j => RationalSumKernel f p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨S, hS, n⟩ := exists_compact_mem_nhds p
  have c1 : Continuous fun p : G K j × G K j => p.1.2 := continuous_fst.snd
  have c2 : Continuous fun p : G K j × G K j => p.2.2 := continuous_snd.snd
  have c3 : Continuous fun p : G K j × G K j => (hI p.1 * hI p.2) ^ N :=
    ((UnitaryConverseTheorem.Cp.C4.hI_cont.comp continuous_fst).mul (UnitaryConverseTheorem.Cp.C4.hI_cont.comp continuous_snd)).pow _
  obtain ⟨u, s, u0, b⟩ := theta ((hS.image c1).union (hS.image c2)) L0 hN
  obtain ⟨B, hB⟩ := (hS.image c3).bddAbove
  have hp : ∀ a, Continuous fun p : G K j × G K j => pt p.1 p.2 a := fun a =>
    LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp ((continuous_fst.inv.mul continuous_const).mul (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_snd))
  have hc : ∀ a, Continuous fun p : G K j × G K j => f a (pt p.1 p.2 a) := fun a => (h.1 a).comp (hp a)
  have bb : ∀ a, ∀ x ∈ S, ‖f a (pt x.1 x.2 a)‖ ≤ C * (B * u a) := fun a x hx => by
    have b1 := b x.1 x.2 (Or.inl ⟨x, hx, rfl⟩) (Or.inr ⟨x, hx, rfl⟩) a
    have b2 : (hI x.1 * hI x.2) ^ N ≤ B := hB ⟨x, hx, rfl⟩
    exact (h.2.2 _ _).trans (mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_right b2 (u0 a))) h.2.1)
  have := continuousOn_tsum (fun a => (hc a).continuousOn) ((s.mul_left B).mul_left C) bb
  exact this.continuousAt n
end
def ell (f : Fa K j) (z y : G K j) : ℂ := PartialWhittakerCoefficient (χK K) 1 (fun z' => PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel f z') y) z
theorem continuous_whittakerIntegrand {φ : G K j → ℂ} (hc : Continuous φ) (g) : Continuous fun u : AdelicColumnRadical j K 1 => φ (u.1.1 * g) * conj (χK K (sA u.1)) :=
  (hc.comp (by fun_prop)).mul (Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)))
theorem whittakerCoeff_smul_add {φ ψ : G K j → ℂ} (a : Continuous φ) (b : Continuous ψ) (c : ℂ) (g) :
    PartialWhittakerCoefficient (χK K) 1 (fun x => c * φ x + ψ x) g = c * PartialWhittakerCoefficient (χK K) 1 φ g + PartialWhittakerCoefficient (χK K) 1 ψ g := by
  simp only [PartialWhittakerCoefficient, add_mul, mul_assoc]
  rw [integral_add (((qV 1).integrableOn (continuous_whittakerIntegrand a g)).const_mul c) ((qV 1).integrableOn (continuous_whittakerIntegrand b g)), integral_const_mul]
theorem continuous_whittakerCoeff_param {φ : G K j → G K j → ℂ} (h : Continuous fun p : G K j × G K j => φ p.1 p.2) (y) :
    Continuous fun z => PartialWhittakerCoefficient (χK K) 1 (φ z) y :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV 1) ((h.comp (continuous_fst.prodMk ((continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd)).mul continuous_const))).mul
    (Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem ell_add {L N : ℕ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex j) < N) {C C' : ℝ} {f f' : Fa K j} (h : Ok L N C f) (h' : Ok L N C' f')
    (c : ℂ) (z y) : ell (fun a Y => c * f a Y + f' a Y) z y = c * ell f z y + ell f' z y := by
  have c1 := h.cont L0 hN
  have c2 := h'.cont L0 hN
  have e : ∀ z', RationalSumKernel (fun a Y => c * f a Y + f' a Y) z' = fun y => c * RationalSumKernel f z' y + RationalSumKernel f' z' y := fun z' => funext fun y => by
    rw [RationalSumKernel, ((h.sum L0 hN z' y).mul_left c).tsum_add (h'.sum L0 hN z' y), tsum_mul_left]; rfl
  have d1 : ∀ z', Continuous (RationalSumKernel f z') := fun z' => Continuous.uncurry_left (f := RationalSumKernel f) z' c1
  have d2 : ∀ z', Continuous (RationalSumKernel f' z') := fun z' => Continuous.uncurry_left (f := RationalSumKernel f') z' c2
  have e2 : (fun z' => PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel (fun a Y => c * f a Y + f' a Y) z') y) =
      fun z' => c * PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel f z') y + PartialWhittakerCoefficient (χK K) 1 (RationalSumKernel f' z') y := funext fun z' => by
    rw [e, whittakerCoeff_smul_add (d1 z') (d2 z')]
  rw [ell, e2, whittakerCoeff_smul_add (continuous_whittakerCoeff_param (φ := RationalSumKernel f) c1 y) (continuous_whittakerCoeff_param (φ := RationalSumKernel f') c2 y)]
  rfl
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open SymplecticTransfer (UniT supA dg qv tμ IntegralGLSubgroup)
open UnitaryConverseTheorem.Cp.C4 (ArchimedeanPlaceSum eA RootRatioProduct nn eU dw)
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ}
theorem mk_cont (v w) : Continuous fun Y : AdelicMatrix₂ K n => mk Y v w := continuous_pi fun i => by
  rcases i with ⟨r, s⟩ | r | r
  · exact continuous_id.matrix_elem r s
  all_goals exact continuous_const
def fk (κ : GL (Fin n) K → ℂ) (Ψ : X (AdeleRingProduct K) n → ℂ) (v w : Fin n → AdeleRingProduct K) : Fa K n := fun a Y => κ a * Ψ (mk Y v w)
def Kap (κ : GL (Fin n) K → ℂ) : Prop := (∀ a, ‖κ a‖ ≤ 1) ∧ ∀ γ, UniT γ → ∀ a, κ (γ * a) = κ a ∧ κ (a * RankinSelbergTheory.rationalInverseTranspose γ) = κ a
theorem Kap.inv {κ} (h : Kap κ) (Ψ : X (AdeleRingProduct K) n → ℂ) (v w) : Inv (fk κ Ψ v w) := fun γ u a =>
  ⟨funext fun Y => by rw [fk, (h.2 γ u a).1, fk], funext fun Y => by rw [fk, (h.2 γ u a).2, fk]⟩
theorem ok_fk_of_bd {κ} (h : ∀ a, ‖κ a‖ ≤ 1) {Ψ : X (AdeleRingProduct K) n → ℂ} {v w} {L N m : ℕ} {C x : ℝ} (c : Continuous Ψ) (b : Bd L (N + m : ℕ) C Ψ)
    (x0 : 0 ≤ x) (hx : ∀ Y, x ≤ ‖inf (mk Y v w)‖) : Ok L N (C * ((1 + x) ^ m)⁻¹) (fk κ Ψ v w) := by
  have C0 := b.nonneg
  refine ⟨fun a => continuous_const.mul (c.comp (mk_cont v w)), by positivity, fun a Y => ?_⟩
  rw [fk, norm_mul, mul_assoc]
  refine (mul_le_of_le_one_left (norm_nonneg _) (h a)).trans ((b.le _).trans (mul_le_mul_of_nonneg_left ?_ C0))
  rw [wt]
  split_ifs with l
  · rw [w0, wt, if_pos (hasFiniteDenominator_of_level_mk l).lev, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
      Real.rpow_natCast, ← mul_inv, pow_add, mul_comm]
    have := (archimedeanEntryBound_norm_inf_mk Y v w).le (norm_nonneg _)
    have := hx Y
    gcongr
  · exact mul_nonneg (by positivity) (RankinSelbergTheory.wt_nonneg _ _ _)
def el (κ : GL (Fin n) K → ℂ) (z y : G K n) (Ψ : X (AdeleRingProduct K) n → ℂ) : ℂ := ell (fk κ Ψ (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) z y
def Alt (κ : GL (Fin n) K → ℂ) (z y : G K n) (α : AdeleRingProduct K) : Prop :=
  (∃ Λ, Nil (n * (n * n)) Λ ∧ ∀ Ψ x, el κ z y (fun p => Ψ (p - x • Λ p)) = χK K (α * x) * el κ z y Ψ) ∨
  ∃ x, 0 ≤ x ∧ ‖α.1‖ ≤ n * x ∧ ∀ Y, x ≤ ‖inf (mk Y (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y))‖ ∧
    ∀ L, Lev L (mk Y (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) → (L : FiniteAdeles₄ K) * α.2 ∈ IntegralFiniteAdeles₃ K
theorem Alt.fin {N₀ : ℕ} (h0 : ∀ y : FiniteAdeles₄ K, (∀ u ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (u * y) = 1) → (N₀ : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K) {κ} {z y : G K n} {α}
    (h : Alt κ z y α) {L m N M Φ} (hΦ : IsSchwartzBruhatWithBounds L m N M Φ) (ne : el κ z y Φ ≠ 0) : ((N₀ * (L * L) : ℕ) : FiniteAdeles₄ K) * α.2 ∈ IntegralFiniteAdeles₃ K := by
  rcases h with ⟨Λ, a, b⟩ | ⟨x, -, -, b⟩
  · have := h0 _ (oscillation_bound_finite_difference a hΦ b ne)
    push_cast; rwa [mul_assoc]
  · obtain ⟨Y, hY⟩ : ∃ Y, Φ (mk Y (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) ≠ 0 := by
      by_contra c
      push Not at c
      exact ne (by simp [el, ell, PartialWhittakerCoefficient, RationalSumKernel, fk, c])
    convert mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) (N₀ * L)) ((b Y).2 L (hΦ.1 _ hY)) using 1
    push_cast; ring
def cA (n m N : ℕ) : ℝ := cO (n * (n * n)) m N + (1 + n) ^ m
theorem cO_nonneg {c : ℝ} (h : 0 ≤ c) (m N) : 0 ≤ cO c m N := by unfold cO; positivity
theorem Alt.arch {κ} (hκ : ∀ a, ‖κ a‖ ≤ 1) {z y : G K n} {α} (h : Alt κ z y α) {L m N : ℕ} {M Θ Φ} (L0 : 0 < L) (hN : RankinSelbergTheory.nd K (MatrixRowColumnIndex n) < N)
    (hΦ : IsSchwartzBruhatWithBounds L m (N + m) M Φ) (c : Continuous Φ) (b : Bd L (N + m : ℕ) M Φ) (Θ0 : 0 ≤ Θ)
    (hΘ : ∀ C f, Ok L N C f → ‖ell f z y‖ ≤ C * Θ) : ‖el κ z y Φ‖ * (1 + ‖α.1‖) ^ m ≤ cA n m N * (M * Θ) := by
  have M0 := b.nonneg
  have o := cO_nonneg (c := n * (n * n)) (by positivity) m N
  rcases h with ⟨Λ, a, e⟩ | ⟨x, x0, a, e⟩
  · have ok : ∀ Ψ C, Continuous Ψ → Bd L N C Ψ → Ok L N C (fk κ Ψ (eL _ n ᵥ* adelicMatrixHom₂ z) (eL _ n ᵥ* adelicMatrixHom₂ y)) := fun Ψ C c b => by
      simpa using ok_fk_of_bd (m := 0) hκ c b le_rfl fun Y => norm_nonneg _
    refine (osc (ℓ := el κ z y) a (by positivity) hΦ c ⟨fun Ψ Ψ' C C' c c' b b' => ?_, fun Ψ C c b => hΘ _ _ (ok Ψ C c b)⟩ Θ0 e).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    have := ell_add L0 hN (ok _ _ c' b') (ok _ _ c b) (-1) z y
    unfold el
    rw [← neg_add_eq_sub (ell _ _ _), ← neg_one_mul (ell _ _ _), ← this]
    congr 1; funext a Y; simp only [fk, Pi.sub_apply]; ring
  · have := hΘ _ _ (ok_fk_of_bd hκ c b x0 fun Y => (e Y).1)
    have l : (1 + ‖α.1‖) ^ m ≤ (1 + n) ^ m * (1 + x) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) _
    calc _ ≤ M * ((1 + x) ^ m)⁻¹ * Θ * ((1 + n) ^ m * (1 + x) ^ m) := mul_le_mul this l (by positivity) (by positivity)
      _ = (1 + n) ^ m * (M * Θ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left o) (by positivity)
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end
