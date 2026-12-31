import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

noncomputable section
namespace AutomorphicGLn.Converse.Automorphy
open Complex ComplexConjugate Filter Topology AutomorphicGLn.Statement
open Cover.Statement (factor)

section
variable {f g : ℂ → ℂ} {s : ℂ}

theorem eventually_codiscrete {P : ℂ → Prop} : (∀ᶠ s in codiscrete ℂ, P s) ↔ ∀ s, ∀ᶠ z in 𝓝[≠] s, P z := by
  simp [codiscrete, eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]

theorem tendsto_punctured (c : Continuous g) (i : g.Injective) (s : ℂ) : Tendsto g (𝓝[≠] s) (𝓝[≠] g s) :=
  c.continuousWithinAt.tendsto_nhdsWithin fun _ h e => h (i e)

theorem analyticAt_conj (h : AnalyticAt ℂ f (conj s)) : AnalyticAt ℂ (fun z => conj (f (conj z))) s := by
  rw [analyticAt_iff_eventually_differentiableAt] at h ⊢
  exact ((continuous_conj.tendsto s).eventually h).mono fun _ => differentiableAt_conj_conj_iff.2

theorem meromorphic_conj (h : Meromorphic f) : Meromorphic fun z => conj (f (conj z)) := fun s =>
  (h (conj s)).imp fun n h => by simpa using analyticAt_conj h

theorem order_conj (h : Meromorphic f) (s : ℂ) :
    meromorphicOrderAt (fun z => conj (f (conj z))) s = meromorphicOrderAt f (conj s) := by
  have t := tendsto_punctured continuous_conj (RingHom.injective _) s
  cases e : meromorphicOrderAt f (conj s) with
  | top => exact meromorphicOrderAt_eq_top_iff.2 (by simpa using t.eventually (meromorphicOrderAt_eq_top_iff.1 e))
  | coe n =>
    obtain ⟨g, a, ne, eq⟩ := (meromorphicOrderAt_eq_int_iff (h _)).1 e
    exact (meromorphicOrderAt_eq_int_iff (meromorphic_conj h s)).2
      ⟨_, analyticAt_conj a, by simpa, (t.eventually eq).mono fun z e => by simp [e]⟩

theorem meromorphic_comp (h : Meromorphic f) (hg : Differentiable ℂ g) : Meromorphic fun z => f (g z) :=
  fun s => (h _).comp_analyticAt (hg.analyticAt s)

theorem order_reflect (h : Meromorphic f) {ε : ℂ} (e : f =ᶠ[codiscrete ℂ] fun s => ε * conj (f (1 - conj s))) (s : ℂ) :
    meromorphicOrderAt f (1 - conj s) = meromorphicOrderAt f s := by
  have m := meromorphic_comp h (g := (1 - ·)) (by fun_prop)
  have le (s) : meromorphicOrderAt f (1 - conj s) ≤ meromorphicOrderAt f s := by
    rw [meromorphicOrderAt_congr (eventually_codiscrete.1 e s), fun_meromorphicOrderAt_mul (.const ε s) (meromorphic_conj m s),
      order_conj m, ← meromorphicOrderAt_comp_of_deriv_ne_zero (g := (1 - ·)) (x := conj s) (by fun_prop) (by simp)]
    exact le_add_of_nonneg_left analyticAt_const.meromorphicOrderAt_nonneg
  exact (le s).antisymm (by simpa using le (1 - conj s))
end

variable {d d' f f' p : ℕ} {α α' : ℕ → Multiset ℂ} {μ μ' : Multiset ℂ} {Λ Λ' : ℂ → ℂ} {s z : ℂ}

def recip (f : ℕ) (μ : Multiset ℂ) (s : ℂ) : ℂ := ((f : ℂ) ^ (s / 2) * (μ.map fun m => Gammaℝ (s + m)).prod)⁻¹

theorem differentiable_prod {g : ℂ → ℂ → ℂ} (h : ∀ m, Differentiable ℂ (g m)) (μ : Multiset ℂ) :
    Differentiable ℂ fun s => (μ.map (g · s)).prod := by
  induction μ using Multiset.induction with
  | empty => simp
  | cons m μ ih => simpa using (h m).fun_mul ih

theorem differentiable_recip (h : 0 < f) : Differentiable ℂ (recip f μ) := by
  unfold recip
  simp only [mul_inv, ← cpow_neg, ← Multiset.prod_map_inv]
  exact .fun_mul (.const_cpow (by fun_prop) (.inl (mod_cast h.ne')))
    (differentiable_prod (fun m => differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m)) μ)

structure IsStandard (d : ℕ) (α : ℕ → Multiset ℂ) (f : ℕ) (μ : Multiset ℂ) (Λ : ℂ → ℂ) : Prop where
  card_α (p : ℕ) : p.Prime → (α p).card = d
  card_μ : μ.card = d
  pos : 0 < f
  bound_α (p : ℕ) : p.Prime → ∀ z ∈ α p, ‖z‖ ≤ √p
  bound_μ : ∀ m ∈ μ, -1 / 2 ≤ m.re
  hasProd (s : ℂ) : 2 < s.re → HasProd (fun p : Nat.Primes => factor α p s) (recip f μ s * Λ s)
  meromorphic : Meromorphic Λ
  poles (s : ℂ) : meromorphicOrderAt Λ s < 0 → s.re = 0 ∨ s.re = 1
  equation : ∃ ε : ℂ, Λ =ᶠ[codiscrete ℂ] fun s => ε * conj (Λ (1 - conj s))

theorem IsStandard.mul (h : IsStandard d α f μ Λ) (h' : IsStandard d' α' f' μ' Λ') :
    IsStandard (d + d') (fun p => α p + α' p) (f * f') (μ + μ') fun s => Λ s * Λ' s where
  card_α p hp := by simp [h.card_α p hp, h'.card_α p hp]
  card_μ := by simp [h.card_μ, h'.card_μ]
  pos := mul_pos h.pos h'.pos
  bound_α p hp z m := (Multiset.mem_add.1 m).elim (h.bound_α p hp z) (h'.bound_α p hp z)
  bound_μ z m := (Multiset.mem_add.1 m).elim (h.bound_μ z) (h'.bound_μ z)
  hasProd s hs := by
    convert (h.hasProd s hs).mul (h'.hasProd s hs) using 1
    · simp only [factor, Multiset.map_add, Multiset.prod_add]
    · simp only [recip, Multiset.map_add, Multiset.prod_add, Nat.cast_mul, natCast_mul_natCast_cpow]; ring
  meromorphic := h.meromorphic.mul h'.meromorphic
  poles s lt := by
    rw [fun_meromorphicOrderAt_mul (h.meromorphic s) (h'.meromorphic s)] at lt
    by_contra n
    exact lt.not_ge (add_nonneg (not_lt.1 (mt (h.poles s) n)) (not_lt.1 (mt (h'.poles s) n)))
  equation := by
    obtain ⟨ε, e⟩ := h.equation
    obtain ⟨ε', e'⟩ := h'.equation
    exact ⟨ε * ε', (e.fun_mul e').mono fun s e => e.trans (by simp only [map_mul]; ring)⟩

end AutomorphicGLn.Converse.Automorphy
