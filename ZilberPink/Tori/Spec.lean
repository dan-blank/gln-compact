import Mathlib
import ZilberPink.Tori.Defs


set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkTori.TorusSpecialization

open Filter NumberField IsDedekindDomain ZilberPinkModular.Z ZilberPinkModularCurves IsogenyEstimate

noncomputable section

theorem R2_holds : ZilberPinkTori.R2 := by
  intro A B L _ _ _ _ _ _ _ hinj φ
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) (RingHom.ker φ)
    (((RingHom.injective_iff_ker_eq_bot _).1 hinj).le.trans bot_le)
  have : Q.LiesOver (RingHom.ker φ) := ⟨hc.symm⟩
  let _ : Algebra (A ⧸ RingHom.ker φ) L := (RingHom.kerLift φ).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker φ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective φ)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker φ) (B ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2
    (Ideal.quotientMap_injective' hc.le)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker φ) (B ⧸ Q) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ((Algebra.IsIntegral.isIntegral (R := A) x).map_of_comp_eq (Ideal.Quotient.mk _) (Ideal.Quotient.mk Q)
      rfl).isAlgebraic⟩
  let ψ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker φ] L := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩

end

end ZilberPinkTori.TorusSpecialization
