import Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
import Functoriality.SmallRank.Statements.IndependentRestatements.CuspFormsGLn
import Functoriality.SmallRank.Statements.Ramanujan.Temperedness
import Functoriality.SmallRank.Statements.Ramanujan.ExactLifts
import Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Functoriality.SmallRank.LFunctions.ArtinConjecture.EulerProductHolomorphy
import Functoriality.SmallRank.Statements.Ramanujan.AsaiPoles
import Functoriality.SmallRank.LFunctions.ExteriorSquare.Statement
section
open Filter Complex Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.AsaiPoleTransport
def HasEntireNonvanishingContinuation {ι : Type} (T : ℂ → ι → ℂ) (P : ℂ → ℂ) : Prop := ∃ (f : ℂ → ℂ) (x₀ : ℝ),
  Differentiable ℂ f ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧ ∀ z : ℂ, x₀ < z.re → ∃ a, HasProd (T z) a ∧ f z = P z * a
theorem meromorphicOrderAt_eq_zero_of_ne_zero {g : ℂ → ℂ} {c : ℂ} (h : AnalyticAt ℂ g c) (n : g c ≠ 0) : meromorphicOrderAt g c = 0 := by
  have : meromorphicOrderAt g c = ((0 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff h.meromorphicAt).2 ⟨g, h, n, by simp⟩
  simpa using this
theorem meromorphicOrderAt_div_sub_eq_neg_one {f : ℂ → ℂ} {c : ℂ} (h : AnalyticAt ℂ f c) (n : f c ≠ 0) :
    meromorphicOrderAt (fun s => f s / (s - c)) c = ((-1 : ℤ) : WithTop ℤ) := by
  have m : MeromorphicAt (fun s => f s / (s - c)) c :=
    h.meromorphicAt.div (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - c) c).meromorphicAt
  refine (meromorphicOrderAt_eq_int_iff m).2 ⟨f, h, n, Eventually.of_forall fun z => ?_⟩
  simp [zpow_neg, div_eq_inv_mul]
theorem noZero0 {f : ℂ → ℂ} (d : Differentiable ℂ f) (n : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) : NoZero f :=
  ⟨fun s _ => (d.analyticAt s).meromorphicAt, fun s hs => .inl (meromorphicOrderAt_eq_zero_of_ne_zero (d.analyticAt s) (n s hs))⟩
theorem analyticAt_div_sub_of_ne {f : ℂ → ℂ} (d : Differentiable ℂ f) {c s : ℂ} (h : s ≠ c) : AnalyticAt ℂ (fun s => f s / (s - c)) s :=
  (d.analyticAt s).div (by fun_prop) (sub_ne_zero.2 h)
theorem noZero1 {f : ℂ → ℂ} (d : Differentiable ℂ f) (n : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) {c : ℂ} (hc : c.re = 1) :
    NoZero fun s => f s / (s - c) := by
  refine ⟨fun s _ => (d.analyticAt s).meromorphicAt.div (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - c) s).meromorphicAt,
    fun s hs => ?_⟩
  by_cases e : s = c
  · subst e
    exact .inr ⟨hc, meromorphicOrderAt_div_sub_eq_neg_one (d.analyticAt s) (n s hs)⟩
  · exact .inl (meromorphicOrderAt_eq_zero_of_ne_zero (analyticAt_div_sub_of_ne d e) (div_ne_zero (n s hs) (sub_ne_zero.2 e)))
theorem re_c (t : ℝ) : (1 + t * I : ℂ).re = 1 := by simp
theorem share1 {f f' : ℂ → ℂ} (d : Differentiable ℂ f) (n : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) (d' : Differentiable ℂ f')
    (n' : ∀ s : ℂ, 1 ≤ s.re → f' s ≠ 0) (t : ℝ) (D : ℝ → Prop) (hD : ∀ u, D u ↔ u = t) :
    Share (fun s => f s / (s - (1 + t * I))) f' D := by
  refine ⟨noZero1 d n (re_c t), noZero0 d' n', fun u => ?_⟩
  have r : 1 ≤ (1 + u * I : ℂ).re := (re_c u).ge
  rw [meromorphicOrderAt_eq_zero_of_ne_zero (d'.analyticAt _) (n' _ r), add_zero]
  by_cases e : u = t
  · subst e
    rw [if_pos ((hD u).2 rfl)]
    exact meromorphicOrderAt_div_sub_eq_neg_one (d.analyticAt _) (n _ r)
  · rw [if_neg fun h => e ((hD u).1 h)]
    have ne : (1 + u * I : ℂ) ≠ 1 + t * I := fun h => e (by
      have := congrArg Complex.im h
      simpa using this)
    exact meromorphicOrderAt_eq_zero_of_ne_zero (analyticAt_div_sub_of_ne d ne) (div_ne_zero (n _ r) (sub_ne_zero.2 ne))
theorem share_comm {L L' : ℂ → ℂ} {D : ℝ → Prop} (h : Share L L' D) : Share L' L D :=
  ⟨h.2.1, h.1, fun t => by rw [add_comm]; exact h.2.2 t⟩
theorem ident {u v : ℂ → ℂ} (du : Differentiable ℂ u) (dv : Differentiable ℂ v) (x : ℝ) (h : ∀ z : ℂ, x < z.re → u z = v z) :
    u = v := by
  have au : AnalyticOnNhd ℂ u Set.univ := fun s _ => du.analyticAt s
  have av : AnalyticOnNhd ℂ v Set.univ := fun s _ => dv.analyticAt s
  refine au.eq_of_eventuallyEq av (z₀ := ((x + 1 : ℝ) : ℂ)) ?_
  have o : IsOpen {z : ℂ | x < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [o.mem_nhds (by simp : ((x + 1 : ℝ) : ℂ) ∈ {z : ℂ | x < z.re})] with z hz using h z hz
theorem pole_pole {ι : Type} {T : ℂ → ι → ℂ} {t u : ℝ} (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I) (b : HasEntireNonvanishingContinuation T fun s => s - 1 - u * I) :
    t = u := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  obtain ⟨g, y, dg, ng, hg⟩ := b
  have e := ident (u := fun s => f s * (s - 1 - u * I)) (v := fun s => g s * (s - 1 - t * I)) (by fun_prop) (by fun_prop) (max x y)
    fun z hz => by
      obtain ⟨a, ha, e1⟩ := hf z ((le_max_left _ _).trans_lt hz)
      obtain ⟨a', ha', e2⟩ := hg z ((le_max_right _ _).trans_lt hz)
      rw [ha.unique ha'] at e1
      simp only [e1, e2]
      ring
  have e' := congrFun e (1 + t * I)
  have : f (1 + t * I) * ((t - u : ℝ) * I) = 0 := by
    have z : g (1 + t * I) * (1 + t * I - 1 - t * I) = 0 := by ring
    simp only [z] at e'
    rw [← e']
    push_cast
    ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (nf _ (re_c t).ge)
  · rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 (by exact_mod_cast h)
    · exact absurd h I_ne_zero
theorem pole_one {ι : Type} {T : ℂ → ι → ℂ} {t : ℝ} (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I) (b : HasEntireNonvanishingContinuation T 1) : False := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  obtain ⟨g, y, dg, ng, hg⟩ := b
  have e := ident (u := f) (v := fun s => g s * (s - 1 - t * I)) df (by fun_prop) (max x y) fun z hz => by
    obtain ⟨a, ha, e1⟩ := hf z ((le_max_left _ _).trans_lt hz)
    obtain ⟨a', ha', e2⟩ := hg z ((le_max_right _ _).trans_lt hz)
    rw [ha.unique ha'] at e1
    simp only [e1, e2, Pi.one_apply]
    ring
  refine nf (1 + t * I) (re_c t).ge ?_
  rw [congrFun e]
  ring
theorem hp1 {ι : Type} {T : ℂ → ι → ℂ} (a : HasEntireNonvanishingContinuation T 1) : ∃ (f : ℂ → ℂ) (x : ℝ), Differentiable ℂ f ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧
    ∀ z : ℂ, x < z.re → HasProd (T z) (f z) := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  refine ⟨f, x, df, nf, fun z hz => ?_⟩
  obtain ⟨a, ha, e⟩ := hf z hz
  simpa [e] using ha
theorem hp2 {ι : Type} {T : ℂ → ι → ℂ} {t : ℝ} (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I) : ∃ (f : ℂ → ℂ) (x : ℝ), Differentiable ℂ f ∧
    (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧ ∀ z : ℂ, x < z.re → HasProd (T z) (f z / (z - (1 + t * I))) := by
  obtain ⟨f, x, df, nf, hf⟩ := a
  refine ⟨f, max x 1, df, nf, fun z hz => ?_⟩
  obtain ⟨a, ha, e⟩ := hf z ((le_max_left _ _).trans_lt hz)
  have n : z - (1 + t * I) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    have r : 1 < z.re := (le_max_right _ _).trans_lt hz
    simp at this
    linarith
  have : f z / (z - (1 + t * I)) = a := by
    have e' : f z = (z - (1 + t * I)) * a := e.trans (by simp only []; ring)
    rw [e']
    field_simp
  rwa [this]
theorem side {ι : Type} {T T' : ℂ → ι → ℂ} {D : ℝ → Prop} {t : ℝ} (hD : ∀ u, D u ↔ u = t) (a : HasEntireNonvanishingContinuation T fun s => s - 1 - t * I)
    (b : HasEntireNonvanishingContinuation T' 1) : ∃ (L L' : ℂ → ℂ) (x : ℝ), (∀ s : ℂ, x < s.re → HasProd (T s) (L s) ∧ HasProd (T' s) (L' s)) ∧
      (∀ s : ℂ, s.re ≠ 1 → AnalyticAt ℂ L s ∧ AnalyticAt ℂ L' s) ∧ Share L L' D := by
  obtain ⟨f, x, df, nf, hf⟩ := hp2 a
  obtain ⟨g, y, dg, ng, hg⟩ := hp1 b
  refine ⟨_, g, max x y, fun s hs => ⟨hf s ((le_max_left _ _).trans_lt hs), hg s ((le_max_right _ _).trans_lt hs)⟩,
    fun s hs => ⟨analyticAt_div_sub_of_ne df fun e => hs (by rw [e]; exact re_c t), dg.analyticAt s⟩, share1 df nf dg ng t D hD⟩
theorem main {ι : Type} (T T' : ℂ → ι → ℂ) (D : ℝ → Prop) (h0 : (∀ t, ¬ D t) → HasEntireNonvanishingContinuation T 1 ∧ HasEntireNonvanishingContinuation T' 1)
    (h1 : ∀ t, D t → (HasEntireNonvanishingContinuation T (fun s => s - 1 - t * I) ∧ HasEntireNonvanishingContinuation T' 1) ∨ (HasEntireNonvanishingContinuation T 1 ∧ HasEntireNonvanishingContinuation T' fun s => s - 1 - t * I)) :
    ∃ (L L' : ℂ → ℂ) (x : ℝ), (∀ s : ℂ, x < s.re → HasProd (T s) (L s) ∧ HasProd (T' s) (L' s)) ∧
      (∀ s : ℂ, s.re ≠ 1 → AnalyticAt ℂ L s ∧ AnalyticAt ℂ L' s) ∧ Share L L' D := by
  by_cases h : ∃ t, D t
  · obtain ⟨t, ht⟩ := h
    have hD : ∀ u, D u ↔ u = t := fun u => ⟨fun hu => by
      rcases h1 t ht with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases h1 u hu with ⟨b, b'⟩ | ⟨b, b'⟩
      · exact (pole_pole a b).symm
      · exact (pole_one a b).elim
      · exact (pole_one b a).elim
      · exact (pole_pole a' b').symm, fun e => e ▸ ht⟩
    rcases h1 t ht with ⟨a, b⟩ | ⟨b, a⟩
    · exact side hD a b
    · obtain ⟨L, L', x, p, q, r⟩ := side hD a b
      exact ⟨L', L, x, fun s hs => (p s hs).symm, fun s hs => (q s hs).symm, share_comm r⟩
  · obtain ⟨a, b⟩ := h0 fun t ht => h ⟨t, ht⟩
    obtain ⟨f, x, df, nf, hf⟩ := hp1 a
    obtain ⟨g, y, dg, ng, hg⟩ := hp1 b
    refine ⟨f, g, max x y, fun s hs => ⟨hf s ((le_max_left _ _).trans_lt hs), hg s ((le_max_right _ _).trans_lt hs)⟩,
      fun s _ => ⟨df.analyticAt s, dg.analyticAt s⟩, noZero0 df nf, noZero0 dg ng, fun t => ?_⟩
    have r : 1 ≤ (1 + t * I : ℂ).re := (re_c t).ge
    rw [meromorphicOrderAt_eq_zero_of_ne_zero (df.analyticAt _) (nf _ r), meromorphicOrderAt_eq_zero_of_ne_zero (dg.analyticAt _) (ng _ r), if_neg fun ht => h ⟨t, ht⟩]
    rfl
end CyclicBaseChange.A.AsaiPoleTransport
end
end
section
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange
namespace ConjugateCuspForm
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]
theorem conj_fs {α : Type*} (s : Set α) (f : α → ℂ) : conj (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, conj (f x) := by
  rw [finsum_mem_def, finsum_mem_def]
  have := (starRingAut (R := ℂ)).toAddEquiv.map_finsum (s.indicator f)
  refine Eq.trans this (finsum_congr fun x => ?_)
  by_cases h : x ∈ s <;> simp [h]
theorem esymm_conj (a : Multiset ℂ) (i : ℕ) : (a.map conj).esymm i = conj (a.esymm i) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun s _ => ?_
  simp [map_multiset_prod]
def cForm (f : Form F) : Form F where
  n := f.n
  pos := f.pos
  φ := fun g => conj (f.φ g)
  cusp :=
    { cont := Complex.continuous_conj.comp f.cusp.cont
      inv := fun γ g => by rw [f.cusp.inv]
      cen := fun z => by
        obtain ⟨c, hc⟩ := f.cusp.cen z
        exact ⟨conj c, fun g => by rw [hc, map_mul]⟩
      bdd := by
        obtain ⟨C, h⟩ := f.cusp.bdd
        exact ⟨C, fun g => by simpa using h g⟩
      cusp := fun i i0 i1 μ _ D hD g => by
        rw [integral_conj, f.cusp.cusp i i0 i1 μ D hD g, map_zero]
      ne := fun e => f.cusp.ne (funext fun g => by simpa using congrFun e g) }
theorem sat_conj {n : ℕ} {φ : G F n → ℂ} {v : Pl F} {a : Multiset ℂ} (h : Sat v φ a) :
    Sat v (fun g => conj (φ g)) (a.map conj) := by
  obtain ⟨c, k, e⟩ := h
  refine ⟨by simpa using c, fun k' hk g => by
    show conj (φ _) = conj (φ _)
    rw [k k' hk], fun ϖ hϖ i hi g => ?_⟩
  have := congrArg conj (e ϖ hϖ i hi g)
  rw [esymm_conj]
  simp only [map_mul, map_pow, Complex.conj_ofReal] at this
  exact (conj_fs _ _).symm.trans this
end ConjugateCuspForm
open ConjugateCuspForm
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology Complex Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.DichotomyMeans
open RamanujanSelberg

def ScaledEulerPolynomial (T : Multiset ℂ) (y : ℂ) : ℂ[X] := (T.map fun z => 1 - C (z * y) * X).prod

lemma Pp_coeff_natDegree_eval (T : Multiset ℂ) (y : ℂ) : (ScaledEulerPolynomial T y).coeff 0 = 1 ∧ (ScaledEulerPolynomial T y).coeff 1 = -(T.sum * y) ∧
    (ScaledEulerPolynomial T y).natDegree ≤ T.card ∧ ∀ x : ℂ, (ScaledEulerPolynomial T y).eval x = inverseEulerFactor T (y * x) := by
  induction T using Multiset.induction_on with
  | empty => simp [ScaledEulerPolynomial, inverseEulerFactor, Polynomial.coeff_one]
  | cons a s ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have e : ScaledEulerPolynomial (a ::ₘ s) y = (1 - C (a * y) * X) * ScaledEulerPolynomial s y := by simp [ScaledEulerPolynomial]
    have d : (1 - C (a * y) * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    refine ⟨?_, ?_, ?_, fun x => ?_⟩
    · rw [e, Polynomial.mul_coeff_zero, i0]; simp
    · rw [e, Polynomial.mul_coeff_one, i0, i1]
      simp [Polynomial.coeff_one]
      ring
    · rw [e, Multiset.card_cons]
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
    · rw [e, Polynomial.eval_mul, i3]
      simp only [inverseEulerFactor, Multiset.map_cons, Multiset.prod_cons]
      simp
      left
      ring

variable {F : Type} [Field F] [NumberField F]

lemma hb {N : ℕ} {A : ArtinSatoTate.Pl F → Multiset ℂ} (hA : ∀ v, (A v).card ≤ N ∧ ∀ a ∈ A v, ‖a‖ ≤ 1) {c : ℝ} (hc : 1 < c)
    {s : ℂ} (hs : c ≤ s.re) (v : ArtinSatoTate.Pl F) :
    ‖ArtinSatoTate.EulerProductHolomorphy.H A v s - 1‖ ≤ 3 ^ N * (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by
  have h := ArtinSatoTate.EulerProductHolomorphy.bound (A v) (ArtinSatoTate.EulerProductHolomorphy.norm_x_le v hs) (ArtinSatoTate.EulerProductHolomorphy.norm_rpow_le v hc) (hA v).2
  refine h.trans ?_
  have : (3 : ℝ) ^ (A v).card ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (hA v).1
  have h0 : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by positivity
  gcongr
  linarith

lemma eul {N : ℕ} {A : ArtinSatoTate.Pl F → Multiset ℂ} (hA : ∀ v, (A v).card ≤ N ∧ ∀ a ∈ A v, ‖a‖ ≤ 1) :
    DifferentiableOn ℂ (fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) {s : ℂ | 1 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun v => ArtinSatoTate.EulerProductHolomorphy.H A v s) (∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) ∧ ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s ≠ 0 := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨c, hc, hcs⟩ := exists_between (show 1 < s.re from hs)
    have hLU := ArtinSatoTate.EulerProductHolomorphy.hasProdLocallyUniformlyOn_euler N A hA hc
    have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hP : DifferentiableOn ℂ (fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) {s : ℂ | c < s.re} := by
      refine TendstoLocallyUniformlyOn.differentiableOn
        (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 hLU)
        (Eventually.of_forall fun T => ?_) hU
      exact DifferentiableOn.fun_finsetProd fun v _ =>
        ArtinSatoTate.EulerProductHolomorphy.differentiableOn_H A (fun v => (hA v).2) v hc
    exact ((hP s hcs).differentiableAt (hU.mem_nhds hcs)).differentiableWithinAt
  · have hs' : 1 < s.re := hs
    have hu : Summable fun v => ‖ArtinSatoTate.EulerProductHolomorphy.H A v s - 1‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb hA hs' le_rfl) (ArtinSatoTate.EulerProductHolomorphy.summable_u hs' _)
    have hm := multipliable_one_add_of_summable hu
    simp only [add_sub_cancel] at hm
    refine ⟨hm.hasProd, ?_⟩
    have := tprod_one_add_ne_zero_of_summable (f := fun v => ArtinSatoTate.EulerProductHolomorphy.H A v s - 1) (fun v => ?_) hu
    · simpa only [add_sub_cancel] using this
    · rw [add_sub_cancel]
      refine inv_ne_zero (ArtinSatoTate.EulerProductHolomorphy.prod_ne_zero _ ?_ (hA v).2)
      exact (ArtinSatoTate.EulerProductHolomorphy.norm_x_le v (le_refl s.re)).trans_lt (lt_of_le_of_lt (ArtinSatoTate.EulerProductHolomorphy.norm_rpow_le v hs') (by norm_num : (1 / 2 : ℝ) < 1))

lemma fix {L E : ℂ → ℂ} {x : ℝ} (hm : MeromorphicOn L Set.univ) (hE : DifferentiableOn ℂ E {s : ℂ | 1 < s.re})
    (hn : ∀ s : ℂ, 1 < s.re → E s ≠ 0) (he : ∀ s : ℂ, x < s.re → 1 < s.re → L s = E s) :
    ∃ L₁ : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → L₁ s = E s) ∧ MeromorphicOn L₁ Set.univ ∧
      (∀ s : ℂ, 1 < s.re → meromorphicOrderAt L₁ s = 0) ∧ ∀ p, meromorphicOrderAt L₁ p ≠ ⊤ := by
  have hUo : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEa : AnalyticOnNhd ℂ E {s : ℂ | 1 < s.re} := hE.analyticOnNhd hUo
  have hh : MeromorphicOn (fun s => L s - E s) {s : ℂ | 1 < s.re} := fun s hs =>
    (hm s trivial).fun_sub (hEa s hs).meromorphicAt
  have htop : ∀ s : ℂ, 1 < s.re → meromorphicOrderAt (fun s => L s - E s) s = ⊤ := by
    intro s hs
    by_contra hne
    let s₁ : ℂ := ((max x 1 + 1 : ℝ) : ℂ)
    have r1 : x < s₁.re := by simp only [s₁, Complex.ofReal_re]; linarith [le_max_left x 1]
    have r2 : 1 < s₁.re := by simp only [s₁, Complex.ofReal_re]; linarith [le_max_right x 1]
    refine hh.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 1).isPreconnected hs r2 hne ?_
    rw [meromorphicOrderAt_eq_top_iff]
    have o1 : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (o1.mem_nhds r1), nhdsWithin_le_nhds (hUo.mem_nhds r2)] with z a b
    rw [he z a b, sub_self]
  have hval : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ L s → L s = E s := by
    intro s hs ha
    have ev := meromorphicOrderAt_eq_top_iff.1 (htop s hs)
    have c : Tendsto (fun s => L s - E s) (𝓝[≠] s) (𝓝 (L s - E s)) :=
      (ha.continuousAt.sub (hEa s hs).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have c0 : Tendsto (fun s => L s - E s) (𝓝[≠] s) (𝓝 0) := tendsto_const_nhds.congr' (ev.mono fun _ h => h.symm)
    exact sub_eq_zero.1 (tendsto_nhds_unique c c0)
  let L₁ : ℂ → ℂ := fun s => if 1 < s.re then E s else L s
  have hc : ∀ p, L₁ =ᶠ[𝓝[≠] p] L := fun p => (hm p trivial).eventually_analyticAt.mono fun s hs => by
    by_cases h : 1 < s.re
    · simp only [L₁, if_pos h]; exact (hval s h hs).symm
    · simp only [L₁, if_neg h]
  have hm₁ : MeromorphicOn L₁ Set.univ := fun p _ => (hm p trivial).congr (hc p).symm
  have ho : ∀ s : ℂ, 1 < s.re → meromorphicOrderAt L₁ s = 0 := by
    intro s hs
    refine (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm₁ s trivial)).1 ⟨E s, hn s hs, ?_⟩
    refine (((hEa s hs).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hs)] with z hz
    simp only [L₁, if_pos (show 1 < z.re from hz)]
  refine ⟨L₁, fun s hs => if_pos hs, hm₁, ho, fun p => ?_⟩
  have r2 : (1 : ℝ) < ((2 : ℂ)).re := by norm_num
  exact hm₁.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (x := (2 : ℂ)) trivial trivial
    (by rw [ho 2 r2]; exact WithTop.zero_ne_top) 

lemma lim {f : ℂ → ℂ} {t : ℝ} (hm : MeromorphicAt f (1 + t * I)) (ht : meromorphicOrderAt f (1 + t * I) ≠ ⊤) :
    ∃ (e : ℤ) (c : ℂ), c ≠ 0 ∧ meromorphicOrderAt f (1 + t * I) = ((-e : ℤ) : WithTop ℤ) ∧
      Tendsto (fun r : ℝ => ((r : ℂ) - 1) ^ e * f (r + t * I)) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ht
  obtain ⟨g, ga, g0, hg⟩ := (meromorphicOrderAt_eq_int_iff hm).1 hn.symm
  refine ⟨-n, g (1 + t * I), g0, by rw [neg_neg]; exact hn.symm, ?_⟩
  have hφ : Tendsto (fun r : ℝ => (r : ℂ) + t * I) (𝓝[>] 1) (𝓝[≠] (1 + t * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => (r : ℂ) + t * I := by fun_prop
      have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with r hr h
      have := congrArg Complex.re h
      simp at this
      exact (ne_of_gt hr) this
  have hgt : Tendsto (fun r : ℝ => g ((r : ℂ) + t * I)) (𝓝[>] 1) (𝓝 (g (1 + t * I))) :=
    (ga.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hφ
  refine hgt.congr' ?_
  filter_upwards [hφ.eventually hg, self_mem_nhdsWithin] with r h hr
  rw [h]
  have e1 : (r : ℂ) + t * I - (1 + t * I) = r - 1 := by ring
  have e2 : ((r : ℂ) - 1) ≠ 0 := by
    intro h0
    have : (r : ℂ) = 1 := sub_eq_zero.1 h0
    have : r = 1 := by exact_mod_cast this
    exact (ne_of_gt hr) this
  rw [e1, smul_eq_mul, ← mul_assoc, ← zpow_add₀ e2]
  simp

end CyclicBaseChange.A.DichotomyMeans
end
end
section
open NumberField IsDedekindDomain Filter Topology Complex Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.DichotomyMeans
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]

lemma isSummableNormSystem_places : IsSummableNormSystem (q : Pl F → ℝ) := by
  refine ⟨fun v => ?_, fun s hs => ?_⟩
  · have := DirichletSeriesPositivity.two_le_norm F v
    simp only [q]
    exact_mod_cast this
  · simpa [q] using ArtinSatoTate.EulerProductHolomorphy.summable_u (F := F) hs 1

lemma q_ne (v : Pl F) : (q v : ℂ) ≠ 0 := by
  have := (isSummableNormSystem_places (F := F)).1 v
  have h : q v ≠ 0 := by linarith
  exact_mod_cast h

theorem one (hL : LogEulerProductOrderEqMean) {T : Pl F → Multiset ℂ} {c : Pl F → ℂ} {S : Finset (Pl F)} {M : ℕ}
    (hT : ∀ v ∉ S, (T v).card ≤ M ∧ (∀ z ∈ T v, ‖z‖ = 1) ∧ ‖c v‖ = 1) {L : ℂ → ℂ} {x : ℝ}
    (hm : MeromorphicOn L Set.univ) (he : Euler (fun v X => inverseEulerFactor (T v) (c v * X)) S x L) :
    ∃ L₁ : ℂ → ℂ, Euler (fun v X => inverseEulerFactor (T v) (c v * X)) S 1 L₁ ∧ MeromorphicOn L₁ Set.univ ∧
      (∀ s : ℂ, 1 < s.re → meromorphicOrderAt L₁ s = 0) ∧ ∀ t : ℝ, ∃ e : ℤ,
        meromorphicOrderAt L₁ (1 + t * I) = ((-e : ℤ) : WithTop ℤ) ∧
        Mean (q : Pl F → ℝ) (fun v => (T v).sum * (c v * (q v : ℂ) ^ (-(t * I)))) e := by
  let A : ArtinSatoTate.Pl F → Multiset ℂ := fun v => if v ∈ S then 0 else (T v).map (c v * ·)
  have hA : ∀ v, (A v).card ≤ M ∧ ∀ a ∈ A v, ‖a‖ ≤ 1 := by
    intro v
    by_cases h : v ∈ S
    · simp [A, h]
    · obtain ⟨h1, h2, h3⟩ := hT v h
      simp only [A, if_neg h, Multiset.card_map]
      refine ⟨h1, fun a ha => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
      rw [norm_mul, h3, h2 z hz, one_mul]
  obtain ⟨hd, hp⟩ := eul hA
  have hH : ∀ (v : Pl F), v ∉ S → ∀ s : ℂ, ArtinSatoTate.EulerProductHolomorphy.H A v s = (inverseEulerFactor (T v) (c v * (q v : ℂ) ^ (-s)))⁻¹ := by
    intro v h s
    simp only [ArtinSatoTate.EulerProductHolomorphy.H, A, if_neg h, inverseEulerFactor, Multiset.map_map, Function.comp_def]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [q]
    push_cast
    ring
  have hEu : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (inverseEulerFactor (T v.1) (c v.1 * (q v.1 : ℂ) ^ (-s)))⁻¹)
      (∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) := by
    intro s hs
    have h1 : HasProd (fun v : {v // v ∉ S} => ArtinSatoTate.EulerProductHolomorphy.H A v.1 s) (∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) :=
      (Function.Injective.hasProd_iff (g := fun v : {v // v ∉ S} => v.1) Subtype.val_injective
        (f := fun v => ArtinSatoTate.EulerProductHolomorphy.H A v s) (fun v hv => ?_)).2 (hp s hs).1
    · have e : (fun v : {v // v ∉ S} => ArtinSatoTate.EulerProductHolomorphy.H A v.1 s) =
          fun v : {v // v ∉ S} => (inverseEulerFactor (T v.1) (c v.1 * (q v.1 : ℂ) ^ (-s)))⁻¹ := funext fun v => hH v.1 v.2 s
      rw [← e]
      exact h1
    · have h : v ∈ S := by
        by_contra h
        exact hv ⟨⟨v, h⟩, rfl⟩
      simp [ArtinSatoTate.EulerProductHolomorphy.H, A, h]
  obtain ⟨L₁, h1, h2, h3, h4⟩ := fix (x := x) hm hd (fun s hs => (hp s hs).2)
    (fun s hx hs => HasProd.unique (he s hx) (hEu s hs))
  refine ⟨L₁, fun s hs => ?_, h2, h3, fun t => ?_⟩
  · rw [h1 s hs]
    exact hEu s hs
  obtain ⟨e, c₀, c0, ho, hl⟩ := lim (h2 _ trivial) (h4 _)
  refine ⟨e, ho, ?_⟩
  let P : Pl F → ℂ[X] := fun v => ScaledEulerPolynomial (T v) (c v * (q v : ℂ) ^ (-(t * I)))
  have hu : ∀ v : Pl F, ‖(q v : ℂ) ^ (-(t * I))‖ = 1 := by
    intro v
    have : 0 < q v := by linarith [(isSummableNormSystem_places (F := F)).1 v]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos this]
    simp
  have hpoly : ∀ v ∉ S, (P v).coeff 0 = 1 ∧ (P v).natDegree ≤ M ∧ ∀ z : ℂ, ‖z‖ < 1 → (P v).eval z ≠ 0 := by
    intro v hv
    obtain ⟨a0, a1, a2, a3⟩ := Pp_coeff_natDegree_eval (T v) (c v * (q v : ℂ) ^ (-(t * I)))
    obtain ⟨b1, b2, b3⟩ := hT v hv
    refine ⟨a0, a2.trans b1, fun z hz => ?_⟩
    simp only [P]
    rw [a3]
    refine ArtinSatoTate.EulerProductHolomorphy.prod_ne_zero _ ?_ fun a ha => (b2 a ha).le
    rw [norm_mul, norm_mul, b3, hu, one_mul, one_mul]
    exact hz
  have hdiff : DifferentiableOn ℂ (fun s => L₁ (s + t * I)) {s : ℂ | 1 < s.re} := by
    have hc : DifferentiableOn ℂ (fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v (s + t * I)) {s : ℂ | 1 < s.re} :=
      DifferentiableOn.comp (g := fun s => ∏' v, ArtinSatoTate.EulerProductHolomorphy.H A v s) (f := fun s : ℂ => s + t * I) hd (by fun_prop)
        fun s hs => by simpa using hs
    exact hc.congr fun s hs => h1 _ (by simpa using hs)
  have hprod : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((q v.1 : ℂ) ^ (-s)))⁻¹)
      (L₁ (s + t * I)) := by
    intro s hs
    have hs' : 1 < (s + t * I).re := by simpa using hs
    rw [h1 _ hs']
    have e : (fun v : {v // v ∉ S} => ((P v.1).eval ((q v.1 : ℂ) ^ (-s)))⁻¹) =
        fun v : {v // v ∉ S} => (inverseEulerFactor (T v.1) (c v.1 * (q v.1 : ℂ) ^ (-(s + t * I))))⁻¹ := funext fun v => by
      simp only [P]
      rw [(Pp_coeff_natDegree_eval _ _).2.2.2, neg_add, Complex.cpow_add _ _ (q_ne v.1)]
      congr 2
      ring
    rw [e]
    exact hEu _ hs'
  have key := (hL (Pl F) q P S M (fun s => L₁ (s + t * I)) c₀ e 1 isSummableNormSystem_places hpoly hdiff c0 hl hprod).1
  have e1 : (fun v => -(P v).coeff 1) = fun v => (T v).sum * (c v * (q v : ℂ) ^ (-(t * I))) :=
    funext fun v => by simp only [P]; rw [(Pp_coeff_natDegree_eval _ _).2.1, neg_neg]
  rwa [e1] at key

end CyclicBaseChange.A.DichotomyMeans
end
end
