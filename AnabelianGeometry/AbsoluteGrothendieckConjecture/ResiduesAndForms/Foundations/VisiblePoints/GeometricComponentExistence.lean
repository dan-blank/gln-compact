import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.LocalResidueStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main

open MvPolynomial
open scoped nonZeroDivisors

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem ge_der_alg {L : Type*} [Field L] [CharZero L] (k0 : Subfield L)
    (δ : Derivation ℤ L L) (hk : ∀ c ∈ k0, δ c = 0) (t : L) (ht : IsAlgebraic k0 t) : δ t = 0 := by
  have : CharZero k0 := (RingHom.charZero_iff (algebraMap k0 L).injective).mpr inferInstance
  have hint := ht.isIntegral
  have hsep : (minpoly k0 t).Separable := (minpoly.irreducible hint).separable
  have hm := minpoly.aeval k0 t
  have hm' := hsep.aeval_derivative_ne_zero hm
  have e := derivation_aeval_of_kills_subfield k0 δ hk t (minpoly k0 t)
  rw [hm, map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hm'

theorem ge_transc {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
    {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (b : Fin (d + 1)) (hb : D' 0 (u y b) ≠ 0) :
    ∀ p : Polynomial K, p ≠ 0 → p.eval₂ (extensionConstHom K d HH) (u y b) ≠ 0 := by
  intro p hp h0
  have : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  have : CharZero HH :=
    charZero_of_injective_algebraMap (algebraMap (GaussCompletion K d) HH).injective
  let k0 : Subfield HH := (extensionConstHom K d HH).fieldRange
  apply hb
  refine ge_der_alg k0 (D' 0) ?_ (u y b) ?_
  · rintro _ ⟨c, rfl⟩
    exact extended_derivation_const_eq_zero D' h.1 0 c
  · let ρ : K →+* k0 := (extensionConstHom K d HH).rangeRestrictField
    refine ⟨p.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).mpr hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h0

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
