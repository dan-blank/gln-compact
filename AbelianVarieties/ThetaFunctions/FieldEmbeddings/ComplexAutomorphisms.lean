import Mathlib

namespace AnalyticThetaSeries.K

open MvPolynomial Cardinal

theorem exists_ringEquiv_of_isTranscendenceBasis₂ {k k' L L' ι κ : Type} [Field k] [Field k'] [Field L] [Field L'] [Algebra k L]
    [Algebra k' L'] [IsAlgClosed L] [IsAlgClosed L'] {v : ι → L} {w : κ → L'}
    (hv : IsTranscendenceBasis k v) (hw : IsTranscendenceBasis k' w)
    (ψ : MvPolynomial ι k ≃+* MvPolynomial κ k') :
    ∃ σ : L ≃+* L', ∀ p, σ (aeval v p) = aeval w (ψ p) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  refine ⟨IsAlgClosure.equivOfEquiv L L' (hv.1.aevalEquiv.symm.toRingEquiv.trans
    (ψ.trans hw.1.aevalEquiv.toRingEquiv)), fun p => ?_⟩
  rw [← hv.1.algebraMap_aevalEquiv, ← hw.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_ringEquiv_over_base_of_card_eq {k L L' : Type} [Field k] [Countable k] [Field L] [Field L'] [Algebra k L]
    [Algebra k L'] [IsAlgClosed L] [IsAlgClosed L'] (h : ℵ₀ < #L) (h' : #L = #L') :
    ∃ σ : L ≃+* L', ∀ a, σ (algebraMap k L a) = algebraMap k L' a := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k L'
  have c1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    mk_le_aleph0 h
  have c2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    mk_le_aleph0 (h' ▸ h)
  obtain ⟨e⟩ := Cardinal.eq.1 (c1.symm.trans (h'.trans c2))
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_isTranscendenceBasis₂ hs ht (renameEquiv k e).toRingEquiv
  exact ⟨σ, fun a => by simpa using hσ (C a)⟩

theorem exists_complex_aut_conjugating_embeddings {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x :=
  @exists_ringEquiv_over_base_of_card_eq L ℂ ℂ _ _ _ _ f.toAlgebra g.toAlgebra _ _
    (mk_complex ▸ aleph0_lt_continuum) rfl

open PrimeSpectrum Topology
end AnalyticThetaSeries.K
