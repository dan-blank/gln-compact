import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open MvPolynomial Classical

section
variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {d : ℕ} (u : Fin d → B)

theorem exists_algHom_vanishing_with_values [IsAlgClosed k] (hi : (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom.IsIntegral)
    (I : Ideal B) (y : Fin d → k) (h : ∀ f : MvPolynomial (Fin d) k, aeval u f ∈ I → eval y f = 0) :
    ∃ x : B →ₐ[k] k, (∀ a ∈ I, x a = 0) ∧ ∀ i, x (u i) = y i := by
  let _ : Algebra (MvPolynomial (Fin d) k) B := (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin d) k) B := ⟨hi⟩
  have : (RingHom.ker (eval y : MvPolynomial (Fin d) k →+* k)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hIQ, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker (eval y : MvPolynomial (Fin d) k →+* k)) I (fun f hf => h f hf)
  have e : ∀ f : MvPolynomial (Fin d) k, Ideal.Quotient.mk Q (aeval u f) = algebraMap k (B ⧸ Q) (eval y f) := by
    intro f
    have : f - C (eval y f) ∈ Q.comap (algebraMap (MvPolynomial (Fin d) k) B) := by
      rw [hc, RingHom.mem_ker]; simp
    have h2 : aeval u (f - C (eval y f)) ∈ Q := this
    rw [map_sub, aeval_C] at h2
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h2
  have : Algebra.IsIntegral k (B ⧸ Q) := ⟨fun b => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p, hp, hb⟩ := hi b
    refine ⟨p.map (eval y), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap k (B ⧸ Q)).comp (eval y) = (Ideal.Quotient.mk Q).comp
        (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom := RingHom.ext fun f => (e f).symm
    rw [this, ← Polynomial.hom_eval₂, hb, map_zero]⟩
  let E : k ≃ₐ[k] (B ⧸ Q) := AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(E.symm : _ →ₐ[k] k).comp (Ideal.Quotient.mkₐ k Q), fun a ha => ?_, fun i => ?_⟩
  · have : Ideal.Quotient.mk Q a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hIQ ha)
    simp [this]
  · have := e (X i)
    simp only [aeval_X, eval_X] at this
    simp [this]

theorem algHom_aeval_eq_aeval_comp {C : Type} [CommRing C] [Algebra k C] (x : B →ₐ[k] C) (f : MvPolynomial (Fin d) k) :
    x (aeval u f) = aeval (fun i => x (u i)) f := by
  rw [← AlgHom.comp_apply, comp_aeval]

end

section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω}

theorem val_aeval_tA (f : MvPolynomial (Fin d) k) : (aeval (tA k t) f : CoordinateIntegralClosure k t).1 = aeval t f :=
  algHom_aeval_eq_aeval_comp (tA k t) (CoordinateIntegralClosure k t).val f

theorem injective_aeval_tA (h : AlgebraicIndependent k t) :
    Function.Injective (aeval (tA k t) : MvPolynomial (Fin d) k →ₐ[k] CoordinateIntegralClosure k t) := fun f g e =>
  h (by rw [← val_aeval_tA, ← val_aeval_tA, e])

theorem isIntegral_aeval_tA (h : AlgebraicIndependent k t) :
    (aeval (tA k t) : MvPolynomial (Fin d) k →ₐ[k] CoordinateIntegralClosure k t).toRingHom.IsIntegral := fun a => by
  obtain ⟨p, hp, ha⟩ : IsIntegral (Algebra.adjoin k (Set.range t)) a.1 := a.2
  refine ⟨p.map (h.aevalEquiv.symm : _ →+* _), hp.map _, Subtype.ext ?_⟩
  show (CoordinateIntegralClosure k t).val.toRingHom _ = 0
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, ← ha]
  congr 1
  refine RingHom.ext fun z => ?_
  obtain ⟨f, rfl⟩ := h.aevalEquiv.surjective z
  rw [h.algebraMap_aevalEquiv, ← val_aeval_tA]
  simp

theorem px_aeval_tA_eq_eval (x : RationalPoints₂ k t) (f : MvPolynomial (Fin d) k) : x (aeval (tA k t) f) = eval (tx x) f := by
  rw [algHom_aeval_eq_aeval_comp]; rfl
end

end ProPGrothendieck.SurfaceActionLimitTower.M
