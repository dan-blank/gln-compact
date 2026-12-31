import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

open Filter Topology
open scoped ComplexConjugate

namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.Arcs (pol)

theorem pol_cons (b : ℂ) (β : Multiset ℂ) (X : ℂ) : pol (b ::ₘ β) X = (1 - b * X) * pol β X := by simp [pol]
theorem pol_diff (β : Multiset ℂ) : Differentiable ℂ (pol β) := by
  induction β using Multiset.induction_on with
  | empty => exact differentiable_const (1 : ℂ)
  | cons b β h => rw [funext (pol_cons b β)]; fun_prop
theorem pol_root {β : Multiset ℂ} {X : ℂ} (h : pol β X = 0) : ∃ b ∈ β, b * X = 1 := by
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  exact ⟨b, hb, (sub_eq_zero.1 e).symm⟩
theorem ident {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) (hg : DifferentiableOn ℂ g {0}ᶜ)
    (h : f =ᶠ[𝓝[≠] 0] g ∨ f =ᶠ[cocompact ℂ] g) : ∀ X ≠ 0, f X = g X := by
  obtain ⟨X, hX, h⟩ : ∃ X ∈ ({0}ᶜ : Set ℂ), f =ᶠ[𝓝 X] g := by
    rcases h with h | h
    · obtain ⟨U, hU, h0, h⟩ := mem_nhdsWithin.1 h
      obtain ⟨X, hX⟩ := nonempty_of_mem (inter_mem_nhdsWithin {0}ᶜ (hU.mem_nhds h0))
      exact ⟨X, hX.1, mem_of_superset ((hU.inter isOpen_compl_singleton).mem_nhds hX.symm) h⟩
    · obtain ⟨K, hK, h⟩ := mem_cocompact.1 h
      obtain ⟨X, hX⟩ := nonempty_of_mem (inter_mem (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact hK.compl_mem_cocompact)
      exact ⟨X, hX.1, mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hX.2) h⟩
  exact (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected hX h

theorem differentiableOn_laurent_functional {G : Type} (l : (G → ℂ) →ₗ[ℂ] ℂ) {L : ℂ → G → ℂ} (h : ∃ Y : ℤ →₀ G → ℂ, ∀ X, L X = Y.sum fun i y => X ^ i • y) :
    DifferentiableOn ℂ (fun X => l (L X)) {0}ᶜ := by
  obtain ⟨Y, h⟩ := h
  simp only [h, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  exact .fun_sum fun i _ => (differentiableOn_zpow i _ (.inl (by simp))).mul_const _

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
