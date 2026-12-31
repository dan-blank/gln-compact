module
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Syzygy
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev relations (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

structure Model (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, Bounded g (base k)) ∧ Bounded g prim ∧
    (∀ l, BoundedPoly g (eqn l) ∧ BoundedPoly g (num l)) ∧ BoundedPoly g minimal ∧ Bounded g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  lead_pos : 0 < lead
  eqn_monic : ∀ l, (eqn l).Monic
  eqn_root : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ relations w
  minimal_monic : minimal.Monic
  minimal_dvd : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ relations w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ relations w
end

def Generated (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ Bounded g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def Relations : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Fam g w →
  Generated (G g) (relations w)

end AbcNumberFields.Syzygy
