import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.SquareQuotientStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Naturality

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

theorem af1_A2Functorial_thm (p : ℕ) [Fact p.Prime] : af1_A2Functorial p := by
  intro R S _ _ _ _ _ _ f ξR ξS hT hξS hξR
  have hker := af1_KerTheta_thm S p ξS hT hξS
  have hmap : WittVector.map (af1_tiltMap p f) ξR ∈ span {ξS} := by
    rw [← hker, RingHom.mem_ker]
    have := RingHom.congr_fun (af1_ThetaNatural_thm p R S f) ξR
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    rw [this, hξR, map_zero]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmap
  refine ⟨Ideal.Quotient.lift (span {ξR ^ 2})
    ((Ideal.Quotient.mk (span {ξS ^ 2})).comp (WittVector.map (af1_tiltMap p f))) ?_, fun a => ?_⟩
  · intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, ← hd]
    exact Ideal.mem_span_singleton'.mpr ⟨WittVector.map (af1_tiltMap p f) c * d ^ 2, by ring⟩
  · rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

end

end AbsoluteGrothendieck.GaussFields.H1
