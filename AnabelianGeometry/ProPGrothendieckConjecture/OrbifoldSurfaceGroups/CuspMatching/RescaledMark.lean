import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {D E X P : Type} [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Group X] [TopologicalSpace X] [Group P] [TopologicalSpace P] [Pf P]

theorem padicUnit_eq_one_of_isOfFinOrder (hp : p ≠ 2) (u : ℤ_[p]ˣ) (h : IsOfFinOrder u) (h1 : (p : ℤ_[p]) ∣ u - 1) : u = 1 := by
  have P : p.Prime := Fact.out
  have pp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨k, k0, hk⟩ := h.exists_pow_eq_one
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd k0.ne' p P.ne_one
  have nu : ∀ v : ℤ_[p]ˣ, ¬ (p : ℤ_[p]) ∣ v := fun v hv => pp.not_unit (isUnit_of_dvd_unit hv v.isUnit)
  have e1 := emultiplicity_pow_prime_pow_sub_pow_prime_pow pp (P.odd_of_ne_two hp) h1 (nu u) a
  have d : (p : ℤ_[p]) ∣ (u : ℤ_[p]) ^ p ^ a - 1 ^ p ^ a := h1.trans (sub_dvd_pow_sub_pow _ _ _)
  have nb : ¬ (p : ℤ_[p]) ∣ (b : ℤ_[p]) := by
    intro hd
    have := (PadicInt.norm_lt_one_iff_dvd _).2 hd
    exact hb (PadicInt.norm_natCast_lt_one_iff.1 this)
  have e2 := emultiplicity_pow_sub_pow_of_prime pp d (by simpa using nu (u ^ p ^ a)) nb
  rw [← pow_mul, ← Units.val_pow_eq_pow_val, hk, e1] at e2
  by_contra hne
  have f : FiniteMultiplicity (p : ℤ_[p]) ((u : ℤ_[p]) - 1) :=
    FiniteMultiplicity.of_prime_left pp fun e => hne (Units.ext (sub_eq_zero.1 e))
  rw [f.emultiplicity_eq_multiplicity] at e2
  simp only [Units.val_one, one_pow, sub_self, emultiplicity_zero] at e2
  exact ENat.top_ne_coe _ (e2.trans (Nat.cast_add _ _).symm)

end ProPGrothendieck.OrbifoldSurfaceGroup
