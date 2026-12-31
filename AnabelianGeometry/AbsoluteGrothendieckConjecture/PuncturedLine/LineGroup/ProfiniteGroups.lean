import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Tactic.Group

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
noncomputable section

theorem totallyDisconnected_quotient_of_isClosed {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [TotallyDisconnectedSpace A] (N : Subgroup A) [N.Normal] (hN : IsClosed (N : Set A)) :
    TotallyDisconnectedSpace (A ⧸ N) := by
  have hI := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := A) ⟨N, hN⟩
  have : TotallySeparatedSpace (A ⧸ N) := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro y y' hyy'
    induction y using QuotientGroup.induction_on with | _ a => ?_
    induction y' using QuotientGroup.induction_on with | _ b => ?_
    have hab : a⁻¹ * b ∉ N := fun h => hyy' (QuotientGroup.eq.2 h)
    obtain ⟨W, hWo, hNW, hW⟩ : ∃ W : Subgroup A, IsOpen (W : Set A) ∧ N ≤ W ∧ a⁻¹ * b ∉ W := by
      by_contra hc
      push Not at hc
      refine hab ?_
      have h1 : a⁻¹ * b ∈ ((⟨N, hN⟩ : ClosedSubgroup A) : Subgroup A) := by
        rw [hI]
        exact Subgroup.mem_sInf.2 fun W hW => hc W hW.1 hW.2
      exact h1
    let U : Set (A ⧸ N) := {q | ∃ f : A, (f : A ⧸ N) = q ∧ a⁻¹ * f ∈ W}
    have hpre : ((↑) : A → A ⧸ N) ⁻¹' U = (fun f => a⁻¹ * f) ⁻¹' (W : Set A) := by
      ext f
      constructor
      · rintro ⟨f', hf', hW'⟩
        have h1 := hNW (QuotientGroup.eq.1 hf')
        have h2 := W.mul_mem hW' h1
        rw [mul_assoc, mul_inv_cancel_left] at h2
        exact h2
      · intro hf
        exact ⟨f, rfl, hf⟩
    refine ⟨U, ?_, ⟨a, rfl, by rw [inv_mul_cancel]; exact W.one_mem⟩, ?_⟩
    · rw [← (QuotientGroup.isQuotientMap_mk N).isClopen_preimage]
      have hcl : IsClopen (W : Set A) := ⟨Subgroup.isClosed_of_isOpen _ hWo, hWo⟩
      rw [hpre]
      exact hcl.preimage (continuous_const_mul a⁻¹)
    · intro hb
      have : b ∈ ((↑) : A → A ⧸ N) ⁻¹' U := hb
      rw [hpre] at this
      exact hW this
  infer_instance

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
