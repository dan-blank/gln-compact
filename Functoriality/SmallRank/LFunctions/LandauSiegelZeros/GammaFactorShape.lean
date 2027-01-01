import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.LevelsAndExponents
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Functoriality.SmallRank.LFunctions.GammaFactors.RankinSelbergData
import Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
section
open Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GammaExponentUniqueness
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open CyclicBaseChange.L
variable {x : Pt} {g g' : ℂ → ℂ} {f f' : ℤ} {A A' : Multiset ℂ}
theorem q1 (x : Pt) : (1 : ℝ) < (SymplecticTransfer.qv x.v : ℝ) := by exact_mod_cast SymplecticTransfer.one_lt_residueCard₇ x.v
theorem q0 (x : Pt) : (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := by
  have := q1 x
  intro h
  have h' : (SymplecticTransfer.qv x.v : ℝ) = 0 := by exact_mod_cast h
  linarith
theorem qp (x : Pt) (w : ℂ) : (SymplecticTransfer.qv x.v : ℂ) ^ w ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q0 x h.1
theorem rat_zero (s : ℂ) : rat x 0 s = 1 := by simp [rat]
theorem rat_cons (z : ℂ) (A : Multiset ℂ) (s : ℂ) : rat x (z ::ₘ A) s =
    (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (z - s)) / (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (z - s + 1)) * rat x A s := by simp [rat]
theorem rat_add (A A' : Multiset ℂ) (s : ℂ) : rat x (A + A') s = rat x A s * rat x A' s := by simp [rat]
theorem rat_shift (A : Multiset ℂ) (s w : ℂ) : rat x A (s + w) = rat x (A.map fun z => z - w) s := by
  simp only [rat, Multiset.map_map, Function.comp_def]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [show z - (s + w) = z - w - s by ring]
theorem gammaFactorShape_mul (h : HasGammaFactorShape x g f A) (h' : HasGammaFactorShape x g' f' A') : HasGammaFactorShape x (fun s => g s * g' s) (f + f') (A + A') := by
  obtain ⟨C, C0, e⟩ := h
  obtain ⟨D, D0, e'⟩ := h'
  refine ⟨C * D, mul_ne_zero C0 D0, (e.mul e').trans (MeromorphicEq.of_eq fun s => ?_)⟩
  rw [rat_add, show -(((f + f' : ℤ) : ℂ) * s) = -(f * s) + -(f' * s) by push_cast; ring,
    Complex.cpow_add _ _ (q0 x)]
  ring
theorem gammaFactorShape_congr (e : MeromorphicEq g g') (h : HasGammaFactorShape x g f A) : HasGammaFactorShape x g' f A :=
  let ⟨C, C0, k⟩ := h; ⟨C, C0, e.symm.trans k⟩
theorem gammaFactorShape_const_mul {c : ℂ} (c0 : c ≠ 0) (h : HasGammaFactorShape x g f A) : HasGammaFactorShape x (fun s => c * g s) f A := by
  obtain ⟨C, C0, e⟩ := h
  exact ⟨c * C, mul_ne_zero c0 C0, ((MeromorphicEq.rfl (f := fun _ => c)).mul e).trans (MeromorphicEq.of_eq fun s => by ring)⟩
theorem gammaFactorShape_shift (z : ℂ) (h : HasGammaFactorShape x g f A) : HasGammaFactorShape x (fun s => g (s + z)) f (A.map fun w => w - z) := by
  obtain ⟨C, C0, e⟩ := h
  refine ⟨C * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * z)), mul_ne_zero C0 (qp x _), (e.shift z).trans (MeromorphicEq.of_eq fun s => ?_)⟩
  rw [rat_shift, show -((f : ℂ) * (s + z)) = -(f * z) + -(f * s) by ring, Complex.cpow_add _ _ (q0 x)]
  ring
theorem gammaFactorShape_one : HasGammaFactorShape x (fun _ => 1) 0 0 := ⟨1, one_ne_zero, MeromorphicEq.of_eq fun s => by simp [rat_zero]⟩
theorem gammaFactorShape_of_monomial {c : ℂ} (c0 : c ≠ 0) (e : MeromorphicEq g fun s => c * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * s))) : HasGammaFactorShape x g f 0 :=
  ⟨c, c0, e.trans (MeromorphicEq.of_eq fun s => by simp [rat_zero])⟩
theorem cod_far {p E : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, p s) (hE : ∀ᶠ s in comap Complex.re atTop, E s) :
    ∃ s, p s ∧ E s := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Filter.eventually_comap.1 hE)
  have k : ∀ᶠ s : ℂ in 𝓝[≠] ((N + 1 : ℝ) : ℂ), N < s.re :=
    nhdsWithin_le_nhds ((Complex.continuous_re.tendsto _).eventually (lt_mem_nhds (by simp)))
  obtain ⟨s, a, b⟩ := ((ev_cod.1 h _).and k).exists
  exact ⟨s, a, hN _ b.le s rfl⟩
theorem nq (x : Pt) (w : ℂ) : ‖(SymplecticTransfer.qv x.v : ℂ) ^ w‖ = (SymplecticTransfer.qv x.v : ℝ) ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [q1 x]) _
theorem pow_far (x : Pt) (w : ℂ) : Tendsto (fun s : ℂ => (SymplecticTransfer.qv x.v : ℂ) ^ (w - s)) (comap Complex.re atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have q := q1 x
  simp only [nq, Complex.sub_re]
  refine (tendsto_rpow_atBot_of_base_gt_one _ q).comp ?_
  have t : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  have := tendsto_atBot_add_const_left _ w.re (tendsto_neg_atTop_atBot.comp t)
  simpa [sub_eq_add_neg, Function.comp_def] using this
theorem rat_far (A : Multiset ℂ) : Tendsto (rat x A) (comap Complex.re atTop) (𝓝 1) := by
  induction A using Multiset.induction with
  | empty => simpa [funext (rat_zero (x := x))] using tendsto_const_nhds
  | cons z A ih =>
    have a := pow_far x z
    have b := pow_far x (z + 1)
    have := ((tendsto_const_nhds (x := (1 : ℂ))).sub a).div ((tendsto_const_nhds (x := (1 : ℂ))).sub b) (by simp) |>.mul ih
    simp only [sub_zero, div_one, mul_one] at this
    refine this.congr fun s => ?_
    simp only [Pi.div_apply]
    rw [rat_cons, show z + 1 - s = z - s + 1 by ring]
theorem ord_le {C D : ℂ} (C0 : C ≠ 0) (D0 : D ≠ 0)
    (e : MeromorphicEq (fun s => C * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * s)) * rat x A s) fun s => D * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f' * s)) * rat x A' s) :
    f' ≤ f := by
  by_contra hlt
  push Not at hlt
  have q := q1 x
  have q0' : 0 < (SymplecticTransfer.qv x.v : ℝ) := by linarith
  have t1 := (rat_far (x := x) A).norm
  have t2 := (rat_far (x := x) A').norm
  rw [norm_one] at t1 t2
  have t3 := (t2.div t1 one_ne_zero).const_mul (‖D‖ / ‖C‖)
  simp only [div_one, mul_one] at t3
  have e1 := t3.eventually (gt_mem_nhds (lt_add_one (‖D‖ / ‖C‖)))
  have e2 := t1.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos))
  have t : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  have e3 := ((tendsto_rpow_atTop_of_base_gt_one _ q).comp t).eventually (eventually_gt_atTop (‖D‖ / ‖C‖ + 1))
  have e4 := t.eventually (eventually_ge_atTop 0)
  obtain ⟨s, es, h1, h2, h3, h4⟩ := cod_far e (e1.and (e2.and (e3.and e4)))
  have c0 : 0 < ‖C‖ := norm_pos_iff.2 C0
  have d0 : 0 < ‖D‖ := norm_pos_iff.2 D0
  simp only [Function.comp_apply] at h3
  simp only [Pi.div_apply] at h1
  have n := congrArg (fun w : ℂ => ‖w‖) es
  simp only [norm_mul, nq, Complex.neg_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero] at n
  set a := (SymplecticTransfer.qv x.v : ℝ) ^ (-((f : ℝ) * s.re)) with ha
  set b := (SymplecticTransfer.qv x.v : ℝ) ^ (-((f' : ℝ) * s.re)) with hb
  have a0 : 0 < a := Real.rpow_pos_of_pos q0' _
  have b0 : 0 < b := Real.rpow_pos_of_pos q0' _
  have k : (SymplecticTransfer.qv x.v : ℝ) ^ s.re ≤ a / b := by
    rw [ha, hb, ← Real.rpow_sub q0']
    refine Real.rpow_le_rpow_of_exponent_le q.le ?_
    have : (1 : ℝ) ≤ (f' : ℝ) - f := by exact_mod_cast (by omega : (1 : ℤ) ≤ f' - f)
    nlinarith
  have k' : a / b = ‖D‖ / ‖C‖ * (‖rat x A' s‖ / ‖rat x A s‖) := by
    field_simp
    linarith
  linarith
theorem ordB : GammaExponentBasicProperties := fun x g g' f f' => by
  refine ⟨fun ⟨A, C, C0, e⟩ ⟨A', D, D0, e'⟩ => le_antisymm (ord_le D0 C0 (e'.symm.trans e)) (ord_le C0 D0 (e.symm.trans e')),
    fun ⟨A, h⟩ ⟨A', h'⟩ => ⟨_, gammaFactorShape_mul h h'⟩, fun e ⟨A, h⟩ => ⟨A, gammaFactorShape_congr e h⟩, fun c c0 ⟨A, h⟩ => ⟨A, gammaFactorShape_const_mul c0 h⟩,
    fun z ⟨A, h⟩ => ⟨_, gammaFactorShape_shift z h⟩, fun ⟨c, c0, e⟩ => ⟨0, gammaFactorShape_of_monomial c0 e⟩, ⟨0, gammaFactorShape_one⟩⟩
end GammaExponentUniqueness
end CyclicBaseChange
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace LocalParameterBounds
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open CyclicBaseChange.L
open GammaExponentUniqueness (q1 q0 qp rat_zero rat_cons nq)
variable {x : Pt}
theorem q2 (x : Pt) : (2 : ℝ) ≤ (SymplecticTransfer.qv x.v : ℝ) := SymplecticTransfer.two_le_residueCard₃ x.v
end LocalParameterBounds
end CyclicBaseChange
end
end
section
open Filter Topology Complex
namespace CyclicBaseChange.C.EntireQuotientOrder
theorem ord_le {N a : ℂ → ℂ} {s : ℂ} (hN : AnalyticAt ℂ N s) (ha : AnalyticAt ℂ a s) (f : analyticOrderAt a s ≠ ⊤)
    (h : analyticOrderAt a s ≤ analyticOrderAt N s) : 0 ≤ meromorphicOrderAt (fun t => N t / a t) s := by
  have e : (fun t => N t / a t) = N * a⁻¹ := by funext t; simp [div_eq_mul_inv]
  rw [e, meromorphicOrderAt_mul hN.meromorphicAt ha.meromorphicAt.inv, meromorphicOrderAt_inv,
    hN.meromorphicOrderAt_eq, ha.meromorphicOrderAt_eq]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 f
  rw [← hm] at h ⊢
  by_cases c : analyticOrderAt N s = ⊤
  · rw [c]; simp
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 c
    rw [← hk] at h ⊢
    have h' : m ≤ k := by exact_mod_cast h
    have e1 : (ENat.map Nat.cast (k : ℕ∞) : WithTop ℤ) = ((k : ℤ) : WithTop ℤ) := rfl
    have e2 : (ENat.map Nat.cast (m : ℕ∞) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) := rfl
    rw [e1, e2, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    exact_mod_cast (by omega : (0 : ℤ) ≤ (k : ℤ) + -(m : ℤ))
theorem div_ent {N a : ℂ → ℂ} (dN : Differentiable ℂ N) (da : Differentiable ℂ a) {z : ℂ} (a0 : a z ≠ 0)
    (h : ∀ s, analyticOrderAt a s ≤ analyticOrderAt N s) : ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ ∀ s, N s = I s * a s := by
  have an : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ s, AnalyticAt ℂ f s := fun d s => d.analyticAt s
  have ma := BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire da a0
  have fin : ∀ s, analyticOrderAt a s ≠ ⊤ := fun s c => ma.2 s (by
    rw [(an da s).meromorphicOrderAt_eq, c]; rfl)
  let H : ℂ → ℂ := fun t => N t / a t
  have mH : MeromorphicOn H Set.univ := fun s _ => (an dN s).meromorphicAt.div (an da s).meromorphicAt
  have nf := meromorphicNFOn_toMeromorphicNFOn H Set.univ
  have oo := fun s => meromorphicOrderAt_toMeromorphicNFOn mH (Set.mem_univ s)
  have aa : ∀ s, AnalyticAt ℂ (toMeromorphicNFOn H Set.univ) s := fun s =>
    (nf trivial).meromorphicOrderAt_nonneg_iff_analyticAt.1 (by
      rw [oo]; exact ord_le (an dN s) (an da s) (fin s) (h s))
  have dI : Differentiable ℂ (toMeromorphicNFOn H Set.univ) := fun s => (aa s).differentiableAt
  refine ⟨_, dI, fun s => congrFun (BaseChangeAndInduction.MeromorphicEq.eq_of_cont (f := N) (g := fun s => toMeromorphicNFOn H Set.univ s * a s) (BaseChangeAndInduction.meromorphicEq_iff.2 fun t => ?_)
    dN.continuous (dI.continuous.mul da.continuous)) s⟩
  filter_upwards [mH.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ t), BaseChangeAndInduction.ev_cod.1 ma.ne t] with u p q
  rw [p]; simp only [H]; rw [div_mul_cancel₀ _ q]
theorem poly_of {I : ℂ → ℂ} {T : ℝ} (dI : Differentiable ℂ I) (h : ∀ p q : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q →
    T ≤ |s.im| → ‖I s‖ ≤ C * (1 + |s.im|) ^ N) : RankinSelbergTheory.Poly I := fun p q => by
  obtain ⟨C, N, b⟩ := h p q
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := p) (b := q)).reProdIm (isCompact_Icc (a := -T) (b := T)) |>.exists_bound_of_continuousOn
    dI.continuous.continuousOn
  refine ⟨max C 0 + max B 0, N, fun s p1 p2 => ?_⟩
  have o : (1 : ℝ) ≤ (1 + |s.im|) ^ N := one_le_pow₀ (by linarith [abs_nonneg s.im])
  have c0 := le_max_right C 0
  have b0 := le_max_right B 0
  by_cases c : T ≤ |s.im|
  · calc ‖I s‖ ≤ C * (1 + |s.im|) ^ N := b s p1 p2 c
      _ ≤ (max C 0 + max B 0) * (1 + |s.im|) ^ N := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        linarith [le_max_left C 0]
  · have m := hB s (Complex.mem_reProdIm.2 ⟨⟨p1, p2⟩, abs_le.1 (not_le.1 c).le⟩)
    calc ‖I s‖ ≤ B := m
      _ ≤ (max C 0 + max B 0) * 1 := by linarith [le_max_left B 0]
      _ ≤ (max C 0 + max B 0) * (1 + |s.im|) ^ N := mul_le_mul_of_nonneg_left o (by linarith)
theorem ent_of {N₁ N₂ a b E R : ℂ → ℂ} (d1 : Differentiable ℂ N₁) (d2 : Differentiable ℂ N₂) (da : Differentiable ℂ a)
    (db : Differentiable ℂ b) (dE : Differentiable ℂ E) (dR : Differentiable ℂ R) (a1 : ∀ s : ℂ, 1 ≤ s.re → a s ≠ 0)
    (b0 : ∀ s : ℂ, s.re ≤ 0 → b s ≠ 0) (le : ∀ s : ℂ, 0 < s.re → s.re < 1 → analyticOrderAt a s ≤ analyticOrderAt E s)
    (hN : ∀ s, N₁ s = E s * R s) (id : ∀ s, N₁ s * b s = N₂ s * a s) :
    ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ (∀ s, N₁ s = I s * a s) ∧ ∀ s, N₂ s = I s * b s := by
  have an : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ s, AnalyticAt ℂ f s := fun d s => d.analyticAt s
  obtain ⟨I, dI, e⟩ := div_ent d1 da (z := 1) (a1 1 (by simp)) fun s => by
    rcases le_or_gt 1 s.re with h | h
    · rw [(an da s).analyticOrderAt_eq_zero.2 (a1 s h)]; exact zero_le
    rcases le_or_gt s.re 0 with g | g
    · have e1 : N₁ * b = N₂ * a := funext id
      have o : analyticOrderAt (N₁ * b) s = analyticOrderAt (N₂ * a) s := by rw [e1]
      rw [analyticOrderAt_mul (an d1 s) (an db s), analyticOrderAt_mul (an d2 s) (an da s),
        (an db s).analyticOrderAt_eq_zero.2 (b0 s g), add_zero] at o
      rw [o]; exact le_add_self
    · have e1 : N₁ = E * R := funext hN
      rw [e1, analyticOrderAt_mul (an dE s) (an dR s)]
      exact (le s g h).trans le_self_add
  refine ⟨I, dI, e, fun s => ?_⟩
  have ma := BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire da (a1 1 (by simp))
  refine congrFun (BaseChangeAndInduction.MeromorphicEq.eq_of_cont (f := N₂) (g := fun s => I s * b s) ?_ d2.continuous (dI.continuous.mul db.continuous)) s
  exact ma.ne.mono fun t h => mul_right_cancel₀ h (by rw [← id t, e t]; ring)
theorem poly_div {I G a F : ℂ → ℂ} {T : ℝ} {c : ℂ} (dI : Differentiable ℂ I) (hI : ∀ s, c * G s * F s = I s * a s)
    (aT : ∀ s : ℂ, T ≤ |s.im| → a s ≠ 0) (hP : ∀ p q : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q → T ≤ |s.im| →
      ‖G s / a s‖ ≤ C * (1 + |s.im|) ^ N) (hF : RankinSelbergTheory.Poly F) : RankinSelbergTheory.Poly I :=
  poly_of (T := T) dI fun p q => by
    obtain ⟨C, N, b⟩ := hP p q
    obtain ⟨C', N', b'⟩ := hF p q
    refine ⟨‖c‖ * C * C', N + N', fun s p1 p2 t => ?_⟩
    have e : I s = c * (G s / a s) * F s := by
      have := aT s t
      field_simp
      linear_combination -(hI s)
    have x := b s p1 p2 t
    have y := b' s p1 p2
    have x0 : 0 ≤ C * (1 + |s.im|) ^ N := (norm_nonneg _).trans x
    rw [e, norm_mul, norm_mul, pow_add]
    calc ‖c‖ * ‖G s / a s‖ * ‖F s‖ ≤ ‖c‖ * (C * (1 + |s.im|) ^ N) * (C' * (1 + |s.im|) ^ N') :=
          mul_le_mul (mul_le_mul_of_nonneg_left x (norm_nonneg _)) y (norm_nonneg _) (mul_nonneg (norm_nonneg _) x0)
      _ = _ := by ring
end CyclicBaseChange.C.EntireQuotientOrder
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GammaExponentUniqueness
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open CyclicBaseChange.L
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b : Cl x} {P Pd : ℂ[X]}
theorem prod_sub (R : Multiset ℂ) (h : (0 : ℂ) ∉ R) (y : ℂ) :
    (R.map fun r => y - r).prod = (R.map fun r => -r).prod * (R.map fun r => 1 - y / r).prod := by
  induction R using Multiset.induction with
  | empty => simp
  | cons r R ih =>
    rw [Multiset.mem_cons, not_or] at h
    have r0 : r ≠ 0 := fun e => h.1 e.symm
    simp only [Multiset.map_cons, Multiset.prod_cons, ih h.2]
    field_simp
    ring
theorem zero_not_mem_roots_of_eval_eq_one (h0 : P.eval 0 = 1) : (0 : ℂ) ∉ P.roots := fun m => by
  have := (Polynomial.mem_roots'.1 m).2
  rw [Polynomial.IsRoot, h0] at this
  exact one_ne_zero this
theorem ne_of_one (h0 : P.eval 0 = 1) : P ≠ 0 := fun e => by simp [e] at h0
theorem split (h0 : P.eval 0 = 1) (y : ℂ) : P.eval y = (P.roots.map fun r => 1 - y / r).prod := by
  have s := IsAlgClosed.splits P
  have e0 := s.eval_eq_prod_roots 0
  rw [h0] at e0
  rw [s.eval_eq_prod_roots y, prod_sub _ (zero_not_mem_roots_of_eval_eq_one h0) y, ← mul_assoc]
  have : (P.roots.map fun r => (0 : ℂ) - r).prod = (P.roots.map fun r => -r).prod := by simp
  rw [this] at e0
  rw [← e0, one_mul]
def ze (x : Pt) (r : ℂ) : ℂ := -Complex.log r / Complex.log (SymplecticTransfer.qv x.v : ℂ)
theorem lq (x : Pt) : Complex.log (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := by
  have q := q1 x
  rw [← Complex.ofReal_log (by linarith)]
  exact_mod_cast (Real.log_pos q).ne'
theorem qv_cpow_neg_ze {r : ℂ} (h : r ≠ 0) : (SymplecticTransfer.qv x.v : ℂ) ^ (-ze x r) = r := by
  rw [Complex.cpow_def_of_ne_zero (q0 x), ze, show Complex.log (SymplecticTransfer.qv x.v : ℂ) * -(-Complex.log r / Complex.log (SymplecticTransfer.qv x.v : ℂ)) = Complex.log r by
    have := lq x
    field_simp, Complex.exp_log h]
theorem qv_cpow_ze {r : ℂ} (h : r ≠ 0) : (SymplecticTransfer.qv x.v : ℂ) ^ (ze x r) = r⁻¹ := by
  rw [← qv_cpow_neg_ze (x := x) h, ← Complex.cpow_neg, neg_neg, qv_cpow_neg_ze h]
theorem ite_iff {p r : Prop} (h : (if p then 1 else 0 : ℕ) = if r then 1 else 0) : p ↔ r := by
  split_ifs at h <;> simp_all
def tt (x : Pt) (r s : ℂ) : ℂ := (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (-s) / r) / (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (-(1 - s)) / r⁻¹)
theorem gammaFactorShape_root_factor {r : ℂ} (r0 : r ≠ 0) : HasGammaFactorShape x (tt x r) 1 {ze x r} := by
  refine ⟨-(SymplecticTransfer.qv x.v : ℂ) ^ (ze x r + 1), neg_ne_zero.2 (qp x _), MeromorphicEq.of_eq fun s => ?_⟩
  have e1 : (SymplecticTransfer.qv x.v : ℂ) ^ (-s) / r = (SymplecticTransfer.qv x.v : ℂ) ^ (ze x r - s) := by
    rw [sub_eq_add_neg, add_comm, Complex.cpow_add _ _ (q0 x), qv_cpow_ze r0, div_eq_mul_inv]
  set z := ze x r with hz
  set w := (SymplecticTransfer.qv x.v : ℂ) ^ (z - s + 1) with hw
  have w0 : w ≠ 0 := qp x _
  have e2 : (SymplecticTransfer.qv x.v : ℂ) ^ (-(1 - s)) / r⁻¹ = w⁻¹ := by
    rw [div_inv_eq_mul, hw, ← Complex.cpow_neg, show -(z - s + 1) = -(1 - s) + -z by ring, Complex.cpow_add _ _ (q0 x), qv_cpow_neg_ze r0]
  have e3 : (SymplecticTransfer.qv x.v : ℂ) ^ (z + 1) * (SymplecticTransfer.qv x.v : ℂ) ^ (-((1 : ℤ) * s)) = w := by
    rw [hw, ← Complex.cpow_add _ _ (q0 x)]; congr 1; push_cast; ring
  have e4 : rat x {z} s = (1 - (SymplecticTransfer.qv x.v : ℂ) ^ (z - s)) / (1 - w) := by simp [rat, hw]
  rw [tt, e1, e2, e4, neg_mul, e3]
  by_cases h1 : w = 1
  · simp [h1]
  · have : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have : 1 - w⁻¹ ≠ 0 := by
      intro h
      apply h1
      field_simp at h
      linear_combination h
    field_simp
    ring
theorem gammaFactorShape_prod_root_factors (R : Multiset ℂ) (h : (0 : ℂ) ∉ R) :
    HasGammaFactorShape x (fun s => (R.map fun r => tt x r s).prod) R.card (R.map (ze x)) := by
  induction R using Multiset.induction with
  | empty => simpa using gammaFactorShape_one (x := x)
  | cons r R ih =>
    rw [Multiset.mem_cons, not_or] at h
    have := gammaFactorShape_mul (gammaFactorShape_root_factor (x := x) (r := r) fun e => h.1 e.symm) (ih h.2)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [Multiset.singleton_add] at this
    rw [show ((R.card + 1 : ℕ) : ℤ) = 1 + R.card by push_cast; ring]
    exact this
theorem pair (Gp : GoodPsi x ψ) (h : Cu a) (h' : Cu b) :
    ∃ f A, HasGammaFactorShape x (gam a b ψ) f A ∧ A.card ≤ dm a ∧ ∀ z ∈ A, tw (nu x z) a = mirrorClass b := by
  obtain ⟨P, Pd, ε, d, s1, s2, f1, f2⟩ := BaseChangeAndInduction.G.cusp_pair Gp h h'
  obtain ⟨p1, p2⟩ := d.one
  obtain ⟨c, f, c0, hε⟩ := d.mono Gp
  have n1 := ne_of_one p1
  have n2 := ne_of_one p2
  have ev : ∀ (Q : ℂ[X]) r, r ≠ 0 → evq x.v Q (ze x r) = Q.eval r := fun Q r r0 => by rw [evq, qv_cpow_neg_ze r0]
  have ev' : ∀ (Q : ℂ[X]) r, r ≠ 0 → evq x.v Q (-ze x r) = Q.eval r⁻¹ := fun Q r r0 => by
    rw [evq, neg_neg, qv_cpow_ze r0]
  have rt : ∀ r, r ≠ 0 → (P.eval r = 0 ↔ tw (nu x (ze x r)) a = mirrorClass b) := fun r r0 => by
    have := f1 (ze x r)
    rw [twistDualCount_singleton, ev P r r0] at this
    exact (ite_iff this).symm
  have rd : ∀ r, r ≠ 0 → (Pd.eval r = 0 ↔ P.eval r⁻¹ = 0) := fun r r0 => by
    have := f2 (ze x r)
    rw [f1, ev Pd r r0, ev' P r r0] at this
    exact (ite_iff this).symm
  have hr : Pd.roots = P.roots.map (fun r => r⁻¹) := by
    refine (Multiset.Nodup.ext (nodup_roots s2) ((nodup_roots s1).map inv_injective)).2 fun r => ⟨fun m => ?_, fun m => ?_⟩
    · have r0 : r ≠ 0 := fun e => zero_not_mem_roots_of_eval_eq_one p2 (e ▸ m)
      exact Multiset.mem_map.2 ⟨r⁻¹, (mem_roots n1).2 ((rd r r0).1 ((mem_roots n2).1 m)), inv_inv r⟩
    · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 m
      have t0 : t ≠ 0 := fun e => zero_not_mem_roots_of_eval_eq_one p1 (e ▸ ht)
      exact (mem_roots n2).2 ((rd _ (inv_ne_zero t0)).2 (by rw [inv_inv]; exact (mem_roots n1).1 ht))
  have rt2 : ∀ s, evq x.v P s / evq x.v Pd (1 - s) = (P.roots.map fun r => tt x r s).prod := fun s => by
    rw [evq, evq, split p1, split p2, hr, Multiset.map_map]
    simp only [tt, Multiset.prod_map_div, Function.comp_def]
  have nz : ∀ r ∈ P.roots, r ≠ 0 := fun r m e => zero_not_mem_roots_of_eval_eq_one p1 (e ▸ m)
  have tz : ∀ r ∈ P.roots, tw (nu x (ze x r)) a = mirrorClass b := fun r m => (rt r (nz r m)).1 ((mem_roots n1).1 m)
  have g := gammaFactorShape_mul (gammaFactorShape_of_monomial (x := x) (g := ε) (f := f) c0 (MeromorphicEq.of_eq hε)) (gammaFactorShape_prod_root_factors P.roots (zero_not_mem_roots_of_eval_eq_one p1))
  rw [zero_add] at g
  refine ⟨_, P.roots.map (ze x), gammaFactorShape_congr (MeromorphicEq.of_eq fun s => ?_) g, ?_, fun z m => ?_⟩
  · rw [d.gam Gp]
    show _ = ε s * evq x.v P s / evq x.v Pd (1 - s)
    rw [mul_div_assoc, rt2]
  · rw [Multiset.card_map]
    by_cases e : P.roots = 0
    · simp [e]
    obtain ⟨r0, m0⟩ := Multiset.exists_mem_of_ne_zero e
    have d0 := h.pos
    have pw : ∀ r ∈ P.roots, r ^ dm a = r0 ^ dm a := fun r m => by
      have k := congrArg BaseChangeAndInduction.cc ((tz r m).trans (tz r0 m0).symm)
      rw [BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont _) d0, BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont _) d0] at k
      have k' := congrArg (fun χ : Chr x => ((χ (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ)) (mul_right_cancel k)
      simpa only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, BaseChangeAndInduction.SupportCharacterSeparation.nu_unif, qv_cpow_neg_ze (nz r m), qv_cpow_neg_ze (nz r0 m0)] using k'
    have sub : P.roots ≤ nthRoots (dm a) (r0 ^ dm a) :=
      (Multiset.le_iff_subset (nodup_roots s1)).2 fun r m => (mem_nthRoots d0).2 (pw r m)
    exact (Multiset.card_le_card sub).trans (card_nthRoots _ _)
  · obtain ⟨r, m', rfl⟩ := Multiset.mem_map.1 m
    exact tz r m'
theorem re_bd {z : ℂ} (h : Cu a) (h' : Cu b) (e : tw (nu x z) a = mirrorClass b) : |z.re| ≤ |nx a| + |nx b| := by
  have k := congrArg nx e
  rw [BaseChangeAndInduction.Cv.exponent_twist_nu h, AutomorphicTensorProduct.nx_thc_eq_neg h'] at k
  rw [abs_le]
  constructor <;> linarith [le_abs_self (nx a), neg_abs_le (nx a), le_abs_self (nx b), neg_abs_le (nx b)]
end GammaExponentUniqueness
end CyclicBaseChange
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GammaExponentUniqueness
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open CyclicBaseChange.L
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b : Cl x}
theorem exists_gammaFactorShape_cuspidal_pair (Gp : GoodPsi x ψ) (ha : Cu a) (T : Multiset (Cl x)) (hT : AllCuspidal T) :
    ∃ f A, HasGammaFactorShape x (multisetGammaFactor {a} T ψ) f A ∧ A.card ≤ dm a * rk T ∧ ∀ z ∈ A, ∃ b ∈ T, tw (nu x z) a = mirrorClass b := by
  induction T using Multiset.induction with
  | empty =>
    have : multisetGammaFactor {a} 0 ψ = fun _ => 1 := funext fun s => by simp [multisetGammaFactor]
    exact ⟨0, 0, this ▸ gammaFactorShape_one, by simp, by simp⟩
  | cons b T ih =>
    obtain ⟨f, A, g, c, m⟩ := ih fun t k => hT t (Multiset.mem_cons_of_mem k)
    have hb := hT b (Multiset.mem_cons_self b T)
    obtain ⟨f', A', g', c', m'⟩ := pair Gp ha hb
    refine ⟨f' + f, A' + A, by rw [multisetGamma_cons_right, multisetGamma_singleton]; exact gammaFactorShape_mul g' g, ?_, fun z k => ?_⟩
    · have e : rk (b ::ₘ T) = dm b + rk T := by simp [rk]
      rw [Multiset.card_add, e, mul_add]
      exact Nat.add_le_add (c'.trans (Nat.le_mul_of_pos_right _ hb.pos)) c
    · rcases Multiset.mem_add.1 k with k | k
      · exact ⟨b, Multiset.mem_cons_self b T, m' z k⟩
      · obtain ⟨t, mt, e⟩ := m z k
        exact ⟨t, Multiset.mem_cons_of_mem mt, e⟩
theorem pp (Gp : GoodPsi x ψ) (S : Multiset (Cl x)) {T : Multiset (Cl x)} (hS : AllCuspidal S) (hT : AllCuspidal T) :
    ∃ f A, HasGammaFactorShape x (multisetGammaFactor S T ψ) f A ∧ A.card ≤ rk S * rk T ∧ ∀ z ∈ A, ∃ a ∈ S, ∃ b ∈ T, tw (nu x z) a = mirrorClass b := by
  induction S using Multiset.induction with
  | empty =>
    have : multisetGammaFactor 0 T ψ = fun _ => 1 := funext fun s => by simp [multisetGammaFactor]
    exact ⟨0, 0, this ▸ gammaFactorShape_one, by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨f, A, g, c, m⟩ := ih fun t k => hS t (Multiset.mem_cons_of_mem k)
    have ha := hS a (Multiset.mem_cons_self a S)
    obtain ⟨f', A', g', c', m'⟩ := exists_gammaFactorShape_cuspidal_pair Gp ha T hT
    refine ⟨f' + f, A' + A, by rw [multisetGamma_cons_left]; exact gammaFactorShape_mul g' g, ?_, fun z k => ?_⟩
    · have e : rk (a ::ₘ S) = dm a + rk S := by simp [rk]
      rw [Multiset.card_add, e, add_mul]
      exact Nat.add_le_add c' c
    · rcases Multiset.mem_add.1 k with k | k
      · exact ⟨a, Multiset.mem_cons_self a S, m' z k⟩
      · obtain ⟨t, mt, e⟩ := m z k
        exact ⟨t, Multiset.mem_cons_of_mem mt, e⟩
end GammaExponentUniqueness
theorem L.ordB : L.GammaExponentBasicProperties := GammaExponentUniqueness.ordB
theorem L.gamF : L.GamF := fun x ψ S T Gp hS hT => by
  obtain ⟨f, A, g, c, m⟩ := GammaExponentUniqueness.pp Gp S hS hT
  refine ⟨f, A, g, c, fun z k => ?_⟩
  obtain ⟨a, ma, b, mb, e⟩ := m z k
  exact ⟨fun h0 => BaseChangeAndInduction.twistDualCount_eq_zero_iff.1 h0 a ma b mb e, a, ma, b, mb, GammaExponentUniqueness.re_bd (hS a ma) (hT b mb) e⟩
end CyclicBaseChange
end
end
