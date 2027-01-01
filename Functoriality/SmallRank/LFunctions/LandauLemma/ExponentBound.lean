import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.EulerProducts
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
open Filter Topology Complex
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL.Ex
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.FamiliesAndTraces AutomorphicComparison EulerProductAnalysis
variable {W : AutomorphicData} {K : TotallyRealSubfield}
theorem hp_open (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
theorem differentiableOn_eulerProduct {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S} {σ : ℝ} (h : ∀ s : ℝ, σ < s → Summable (term c S s)) :
    DifferentiableOn ℂ (EulerProductFunction c S) {s | σ < s.re} := fun s hs => by
  obtain ⟨x, h1, h2⟩ := exists_between (show σ < s.re from hs)
  have := differentiableOn_tsum_of_summable_norm (h x h1).norm (U := {s : ℂ | x < s.re})
    (F := fun i s => term c S s i) (fun i => Differentiable.differentiableOn (by
      unfold term
      exact (((differentiable_id.const_mul _).neg.const_cpow (.inl (residueCard_cast_ne_zero₇ _))).const_mul _).div_const _))
    (hp_open x) fun i w hw => by
      have q : (1 : ℝ) ≤ qv i.1.1 := by have := two_le_qv₂ i.1.1; exact_mod_cast (by omega)
      rw [norm_term, norm_term, ofReal_re]
      have hw : x ≤ w.re := le_of_lt hw
      gcongr
  exact (this.differentiableAt ((hp_open x).mem_nhds h2)).cexp.differentiableWithinAt
theorem ext_hp {f g : ℂ → ℂ} {σ : ℝ} (hf : DifferentiableOn ℂ f {s | σ < s.re})
    (hg : DifferentiableOn ℂ g {s | σ < s.re}) (x₀ : ℝ)
    (h : ∀ s : ℂ, x₀ < s.re → f s = g s) : ∀ s : ℂ, σ < s.re → f s = g s := by
  have m : max σ x₀ < (((max σ x₀ + 1 : ℝ) : ℂ)).re := by simp
  exact (hf.analyticOnNhd (hp_open σ)).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd (hp_open σ))
    (convex_halfSpace_re_gt σ).isPreconnected ((le_max_left _ _).trans_lt m)
    (mem_of_superset ((hp_open _).mem_nhds m) fun s hs => h s ((le_max_right _ _).trans_lt hs))
theorem nz {c : TotallyRealFieldFinitePlace K → ℕ → ℝ} (c0 : ∀ v k, 0 ≤ c v k) {S : Finset (Pl K)} {x₀ σ : ℝ} {F : ℂ → ℂ}
    (sm : Summable (term (fun v k => (c v k : ℂ)) S x₀)) (dF : DifferentiableOn ℂ F {s | σ < s.re})
    (h : ∀ s : ℂ, x₀ < s.re → F s = EulerProductFunction (fun v k => (c v k : ℂ)) S s) (s : ℂ) (hs : σ < s.re) : F s ≠ 0 := by
  have := DirichletSeriesPositivity.landauExp _ (fun v : Out S => (qv v.1 : ℝ)) (fun v k => c v.1 k) F σ x₀
    (fun v => by have := two_le_qv₂ v.1; exact_mod_cast (by omega)) (fun v => c0 v.1) ((ser_iff S c _).2 sm) dF
    fun z hz => by rw [serC_eq, h z hz, EulerProductFunction]
  rw [ext_hp dF (differentiableOn_eulerProduct fun s hs => (ser_iff S c s).1 (this s hs)) x₀ h s hs]
  exact exp_ne_zero _
variable (lf : LocalFacts W) (sh : LocalFactorShape W)
include lf sh
omit lf sh in
theorem zero {l : Loc} (H : l.Laws) (h0 : l.Linv l.one 0 = 0) {φ : l.Par} {c x y} (hx : (c, x) ∈ φ)
    (hy : (c, y) ∈ φ) : ParameterLFactorInv (tenP φ (dualP φ)) ((y - x : ℝ) : ℂ) = 0 := by
  have h1 : l.dual c ∈ l.ten (l.dual c) l.one := by
    have := mem_tensorParameter.1 (show (l.dual c, (0 : ℝ)) ∈ tenP {(l.dual c, (0 : ℝ))} {(l.one, 0)} by
      rw [H.tensorParameter_one]; simp)
    simpa using this
  have h2 := H.frob _ _ _ h1
  rw [H.dual_dual] at h2
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨(l.one, x - y), mem_tensorParameter.2
    ⟨_, hx, _, Multiset.mem_map_of_mem _ hy, h2, sub_eq_add_neg _ _⟩, ?_⟩)
  rw [← h0]; congr 1; simp
omit lf sh in
theorem neg_mem {α : Type} {φ : Multiset (α × ℝ)} (h : φ.map (fun a => (a.1, -a.2)) = φ) {a} (ha : a ∈ φ) :
    (a.1, |a.2|) ∈ φ ∧ (a.1, -|a.2|) ∈ φ := by
  have : (a.1, -a.2) ∈ φ := h ▸ Multiset.mem_map_of_mem _ ha
  rcases abs_cases a.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  exacts [⟨ha, this⟩, ⟨this, by rwa [neg_neg]⟩]
end AutomorphicRepresentationsGL.Ex
