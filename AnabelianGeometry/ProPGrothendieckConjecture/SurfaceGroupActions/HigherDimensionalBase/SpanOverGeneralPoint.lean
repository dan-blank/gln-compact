import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Polynomial Classical
open scoped IntermediateField nonZeroDivisors

theorem exists_extension_of_isIntegral_of_injective {A B k : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field k] [IsAlgClosed k] (g : A →+* B) (hg : g.IsIntegral)
    (hi : Function.Injective g) (φ : A →+* k) (h : Function.Injective φ) : ∃ ψ : B →+* k, ∀ a, ψ (g a) = φ a := by
  let := g.toAlgebra
  let := φ.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hg⟩
  have : FaithfulSMul A k := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  let l : B →ₐ[A] k := IsAlgClosed.lift
  exact ⟨l.toRingHom, l.commutes⟩

theorem exists_extension_of_isIntegral_of_ker_le {A B k : Type} [CommRing A] [CommRing B] [Field k] [IsAlgClosed k] (g : A →+* B) (hg : g.IsIntegral)
    (φ : A →+* k) (h : RingHom.ker g ≤ RingHom.ker φ) : ∃ ψ : B →+* k, ∀ a, ψ (g a) = φ a := by
  let := g.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hg⟩
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal B) h
  let φ' : A ⧸ Q.comap (algebraMap A B) →+* k := Ideal.Quotient.lift _ φ (fun a ha => by rwa [hc] at ha)
  have hi : Function.Injective φ' := RingHom.lift_injective_of_ker_le_ideal _ _ hc.ge
  obtain ⟨l, hl⟩ := exists_extension_of_isIntegral_of_injective (algebraMap (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q)) (algebraMap_isIntegral_iff.2 inferInstance)
    Ideal.algebraMap_quotient_injective φ' hi
  exact ⟨l.comp (Ideal.Quotient.mk Q), fun a => hl (Ideal.Quotient.mk _ a)⟩

variable {R B : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Algebra.IsIntegral R B]

end ProPGrothendieck.SurfaceActionLimitTower.M
