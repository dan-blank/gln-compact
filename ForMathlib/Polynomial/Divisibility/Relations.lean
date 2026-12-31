import ForMathlib.Polynomial.Divisibility.Resultant

open IntermediateField MvPolynomial

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

theorem aeval_optionElim (P : MvPolynomial (Option σ) R) (x : S) (y : σ → S) :
    aeval (fun o ↦ o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP]

end MvPolynomial

theorem isIntegral_adjoin_range_iff_isIntegralElem {R L ι : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {t : ι → L} {a : L} : IsIntegral (Algebra.adjoin R (Set.range t)) a ↔
      (aeval t : MvPolynomial ι R →ₐ[R] L).toRingHom.IsIntegralElem a := by
  let j : MvPolynomial ι R →ₐ[R] L := aeval t
  let : Algebra (MvPolynomial ι R) L := j.toRingHom.toAlgebra
  let : Algebra (MvPolynomial ι R) j.range := j.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι R) j.range L := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (MvPolynomial ι R) j.range :=
    Algebra.isIntegral_of_surjective j.rangeRestrict_surjective
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨isIntegral_trans a, .tower_top⟩

namespace AlgebraicIndependent

variable {R A ι τ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing A]
  [IsDomain A] [Algebra R A]

omit [IsDomain A] in
theorem aeval_eq_zero_iff_dvd {x : ι → A} {e : Option τ ≃ ι}
    (hx : AlgebraicIndependent R (x ∘ e ∘ some))
    {Q : MvPolynomial ι R} (hQ : Irreducible Q) (root : aeval x Q = 0) (P : MvPolynomial ι R) :
    aeval x P = 0 ↔ Q ∣ P := by
  let φ := (renameEquiv R e.symm).trans (optionEquivLeft R τ)
  have value (P) : (φ P).eval₂ (aeval (x ∘ e ∘ some)).toRingHom (x (e none)) = aeval x P := by
    have x_eq : (·.elim (x (e none)) (x ∘ e ∘ some)) ∘ e.symm = x :=
      (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
    rw [← Polynomial.eval_map, AlgEquiv.trans_apply, ← aeval_optionElim, renameEquiv_apply,
      aeval_rename, x_eq]
  rw [← value, (hQ.map φ).eval₂_eq_zero_iff_dvd hx ((value Q).trans root), map_dvd_iff]

end AlgebraicIndependent
