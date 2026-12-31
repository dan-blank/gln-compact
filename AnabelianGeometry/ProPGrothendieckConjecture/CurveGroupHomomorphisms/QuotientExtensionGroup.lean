import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck
open IntermediateField
theorem exists_index_openSubgroup_eq_pow_of_proP {p : ℕ} (hp : p.Prime) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (U : OpenSubgroup Q) : ∃ e, U.toSubgroup.index = p ^ e := by
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, he⟩ := hQ U.toSubgroup.normalCore
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
  exact exists_eq_pow_of_dvd_prime_pow hp (he ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
section
variable {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω}
theorem maxProPUnramifiedKernel_le_comap {p : ℕ} (hp : p.Prime) (hK : ∀ x : Ω, IsAlgebraic K' x ↔ IsAlgebraic K x) (r : Ge L' →* Ge L) (hc : Continuous r)
    (hr : ∀ s x, (r s).1 x = s.1 x) : MaxProPUnramifiedKernel L' ∅ p ≤ (MaxProPUnramifiedKernel L ∅ p).comap r := fun s hs => by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, he⟩, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hs (U.comap r) ⟨h1.comap r, h2.preimage hc, exists_eq_pow_of_dvd_prime_pow (e := e) hp ?_, fun V hV _ t ht =>
    h4 V ⟨hV.1, fun x hx => hV.2 x ((hK x).2 hx)⟩ (Set.notMem_empty _) (r t) fun x hx => by rw [hr]; exact ht x hx⟩
  rw [Subgroup.index_comap, ← he]
  exact Subgroup.relIndex_dvd_index_of_normal U _
theorem exists_continuous_galois_hom_toRingEquiv_eq [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic L' Ω] (hL : ∀ x ∈ L, x ∈ L') :
    ∃ r : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω), Continuous r ∧ ∀ s, (r s).toRingEquiv = s.toRingEquiv := by
  let r : (Ω ≃ₐ[L'] Ω) →* (Ω ≃ₐ[L] Ω) := MonoidHom.mk'
    (fun s => { s.toRingEquiv with commutes' := fun c => s.commutes ⟨c.1, hL _ c.2⟩ }) fun _ _ => rfl
  refine ⟨r, continuous_of_continuousAt_one r fun W hW => ?_, fun _ => rfl⟩
  rw [map_one] at hW
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
  exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun t ht => hS _ ht⟩
end
end ProPGrothendieck
