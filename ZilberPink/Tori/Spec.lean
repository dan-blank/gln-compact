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

theorem spec {I E L : Type} [Field E] [Field L] [IsAlgClosed L] (α : MvPolynomial I ℤ →+* E)
    (β : MvPolynomial I ℤ →+* L) (hα : Function.Injective α) {b : MvPolynomial I ℤ} (hb : β b ≠ 0) :
    ∃ (S : Subring E) (χ : MvPolynomial I ℤ →+* S) (ψ : S →+* L), (∀ a, (χ a : E) = α a) ∧ (∀ a, ψ (χ a) = β a) ∧
      ∀ (m : Polynomial (MvPolynomial I ℤ)) (u : E), m.leadingCoeff ∣ b → m.eval₂ α u = 0 → u ∈ S := by
  have b0 : α b ≠ 0 := fun h => hb (by rw [hα (h.trans α.map_zero.symm), map_zero])
  let A := Localization.Away b
  let _ : Algebra A E := (IsLocalization.Away.lift b b0.isUnit).toAlgebra
  let _ : Algebra (MvPolynomial I ℤ) E := α.toAlgebra
  have hA : ∀ a, algebraMap A E (algebraMap _ A a) = α a := IsLocalization.Away.lift_eq b b0.isUnit
  have : IsScalarTower (MvPolynomial I ℤ) A E := .of_algebraMap_eq fun a => (hA a).symm
  have hi : Function.Injective (algebraMap A E) := (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨⟨c, s⟩, e⟩ := IsLocalization.surj (Submonoid.powers b) a
    have h1 := congrArg (algebraMap A E) e
    rw [map_mul, ha, zero_mul, hA, eq_comm, map_eq_zero_iff _ hα] at h1
    rw [h1, map_zero] at e
    exact (IsLocalization.map_units A s).mul_left_eq_zero.1 e
  obtain ⟨ψ, hψ⟩ := R2_holds A (integralClosure A E) L (fun a a' h => hi (congrArg Subtype.val h))
    (IsLocalization.Away.lift b hb.isUnit)
  refine ⟨(integralClosure A E).toSubring, (algebraMap A (integralClosure A E)).comp (algebraMap _ A), ψ, hA,
    fun a => (hψ _).trans (IsLocalization.Away.lift_eq b hb.isUnit a), fun m u ⟨c, hc⟩ h => ?_⟩
  have h1 : IsIntegral A (α m.leadingCoeff * u) := (isIntegral_leadingCoeff_smul m u h).tower_top
  have h2 := congrArg (algebraMap A E) (IsLocalization.Away.mul_invSelf (S := A) b)
  rw [map_mul, hA, map_one] at h2
  have h3 := (isIntegral_algebraMap (x := IsLocalization.Away.invSelf (S := A) b * algebraMap _ A c)).mul h1
  rwa [map_mul, hA, ← mul_assoc, mul_assoc _ (α c), ← map_mul, mul_comm c, ← hc, mul_comm _ (α b), h2,
    one_mul] at h3

end

end ZilberPinkTori.TorusSpecialization
