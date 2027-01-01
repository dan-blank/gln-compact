import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine

noncomputable section
namespace ProPGrothendieck.MarkedLine
open PowerSeries
theorem hilbert90_isLocallyConstant_cocycle {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (κ : (Ω ≃ₐ[F] Ω) → Ω) (hκ : IsLocallyConstant κ) (k0 : ∀ g, κ g ≠ 0)
    (cc : ∀ g h, κ (g * h) = κ g * g (κ h)) : ∃ r ≠ 0, ∀ g, g r = κ g * r := by
  have k1 : κ 1 = 1 := by have := cc 1 1; rw [mul_one] at this; exact (mul_eq_left₀ (k0 1)).1 this.symm
  obtain ⟨E, hE, hk⟩ := (krullTopology_mem_nhds_one_iff F Ω _).1 ((hκ {1}).mem_nhds k1)
  let N := E.fixingSubgroup
  let ρ : (Ω ≃ₐ[F] Ω) ⧸ N → (E →ₐ[F] Ω) := fun q => (q.out : Ω →ₐ[F] Ω).comp E.val
  have hρ : Function.Injective ρ := by
    intro q q' e
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => q.out.symm_apply_eq.2 (DFunLike.congr_fun e ⟨x, hx⟩).symm
  haveI := Finite.of_injective ρ hρ
  letI := Fintype.ofFinite ((Ω ≃ₐ[F] Ω) ⧸ N)
  have li := (linearIndependent_monoidHom E Ω).comp (fun q => ((ρ q : E →ₐ[F] Ω) : E →* Ω)) fun q q' e => hρ (AlgHom.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨y, hy⟩ : ∃ y : E, ∑ q : (Ω ≃ₐ[F] Ω) ⧸ N, (κ q.out)⁻¹ * q.out (y : Ω) ≠ 0 := by
    by_contra! hn
    exact inv_ne_zero (k0 _) (Fintype.linearIndependent_iff.1 li (fun q => (κ q.out)⁻¹) (funext fun y => (Finset.sum_apply ..).trans (hn y)) (1 : Ω ≃ₐ[F] Ω))
  refine ⟨_, hy, fun g => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g) fun q : (Ω ≃ₐ[F] Ω) ⧸ N => (κ q.out)⁻¹ * q.out (y : Ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (g * q.out)
  have e : (MulAction.toPerm g q : _ ⧸ N) = ((g * q.out :) : _ ⧸ N) := (MulAction.Quotient.mk_smul_out N g q).symm
  have h1 : κ n = 1 := hk n.2
  have h2 : n.1 (y : Ω) = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 n.2 y y.2
  have := k0 g
  rw [e, hn, cc, h1, map_one, mul_one, cc, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, map_mul, map_inv₀, mul_inv]
  field_simp
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
end ProPGrothendieck.MarkedLine
