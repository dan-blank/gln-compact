import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.KernelGenerator

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

theorem wittVector_mem_nonZeroDivisors_of_coeff_zero (ξ : WittVector p (PreTilt R p)) (h0 : ξ.coeff 0 ∈ nonZeroDivisors (PreTilt R p)) :
    ξ ∈ nonZeroDivisors (WittVector p (PreTilt R p)) := by
  have key : ∀ n (a : WittVector p (PreTilt R p)), a * ξ = 0 →
      a ∈ Ideal.span {(p : WittVector p (PreTilt R p)) ^ n} := by
    intro n
    induction n with
    | zero => intro a _; simp
    | succ n ih =>
      intro a ha
      have hc : a.coeff 0 = 0 := by
        have : a.coeff 0 * ξ.coeff 0 = 0 := by
          rw [← constantCoeff_apply, ← constantCoeff_apply, ← map_mul, ha, map_zero]
        exact (mem_nonZeroDivisors_iff.mp h0).2 _ this
      rw [← mem_span_p_iff_coeff_zero_eq_zero] at hc
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      have hb : b * ξ = 0 := by
        apply eq_zero_of_p_mul_eq_zero
        rw [← ha]; ring
      obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp (ih b hb)
      refine Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩
      rw [← hc', pow_succ]; ring
  have hz : ∀ a : WittVector p (PreTilt R p), a * ξ = 0 → a = 0 := by
    intro a ha
    ext m
    have := (mem_span_p_pow_iff_le_coeff_eq_zero a (m + 1)).mp (key (m + 1) a ha) m
      (Nat.lt_succ_self m)
    simpa using this
  exact mem_nonZeroDivisors_iff.mpr ⟨fun a ha => hz a (by rw [mul_comm]; exact ha), hz⟩

end

end AbsoluteGrothendieck.GaussFields.H1
