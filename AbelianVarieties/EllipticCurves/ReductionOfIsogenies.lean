import AbelianVarieties.EllipticCurves.IsogenyPointCount
import AbelianVarieties.EllipticCurves.TorsionPoints
import AbelianVarieties.EllipticCurves.LocalPolynomial
import AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import AbelianVarieties.EllipticCurves.ReductionHomomorphism

namespace Map
open WeierstrassCurve Polynomial IsLocalRing Filter Function
open scoped Classical

section Core
variable {O L k : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianLocalRing O] [Field L] [Algebra O L] [IsFractionRing O L] [Field k]
  {ρ : O →+* AlgebraicClosure k} (hρ : Surjective ρ) [IsLocalHom ρ]
  {U U' : WeierstrassCurve O} {W W' : WeierstrassCurve k} [(U'.baseChange L).IsElliptic]
  (hW' : U'.map ρ = W'.baseChange _) {A : Type*} [AddCommGroup A]
  {red : A →+ Pt W (AlgebraicClosure k)} (hs : Surjective red)
  (φ : A →+ (U'.baseChange L).toAffine.Point)
include hρ hW' hs

variable {K : Type*} [Field K] [Algebra K L]

omit hρ hW' hs in
variable (ρ red) in
def UnitMul (h : A → L) (c : K) : Prop := ∃ p q : MvPolynomial (Fin 2) k,
  ∀ᶠ P in comap red cofinite, let ev := MvPolynomial.aeval (R := k) ![xc (red P), yc (red P)]
    ev q ≠ 0 ∧ ∃ u : O, h P = algebraMap K L c * algebraMap O L u ∧ ρ u ≠ 0 ∧ ρ u = ev p / ev q

variable (hK : ∀ c : K, val O L (algebraMap K L c) ≤ 1 →
  ∃ z a, algebraMap K L c = algebraMap O L z ∧ ρ z = algebraMap k _ a)
include hK

omit hρ hW' hs [HenselianLocalRing O] [IsLocalHom ρ] in
lemma UnitMul.exists_red {h : A → L} {c : K} (H : UnitMul ρ red h c) (t : K)
    (hc : val O L (algebraMap K L (t * c)) ≤ 1) : ∃ p q : MvPolynomial (Fin 2) k,
      ∀ᶠ P in comap red cofinite, let ev := MvPolynomial.aeval (R := k) ![xc (red P), yc (red P)]
        ev q ≠ 0 ∧ ∃ x : O, algebraMap K L t * h P = algebraMap O L x ∧ ρ x = ev p / ev q := by
  obtain ⟨p, q, H⟩ := H
  obtain ⟨z, a, hz, ha⟩ := hK _ hc
  refine ⟨.C a * p, q, ?_⟩
  filter_upwards [H] with P ⟨hq, u, e, _, hu⟩
  exact ⟨hq, z * u, by rw [e, ← mul_assoc, ← map_mul, hz, map_mul], by simp [ha, hu, mul_div_assoc]⟩

end Core

lemma Tate.ne_zero {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
    {V : WeierstrassCurve R} {T c} (h : Tate π V T c) : c ≠ 0 := by
  induction h with
  | mult V n h₃ h₄ h₆ _ _ h =>
    have : n ≠ 0 := by
      rintro rfl
      exact h (by simpa using dvd_Δ h₃ h₄ h₆)
    split_ifs <;> omega
  | change _ _ _ _ _ h => exact h
  | rescale _ _ _ _ _ _ _ _ h => exact h
  | _ => first | omega | split_ifs <;> omega

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V V' : WeierstrassCurve R}

end Map
