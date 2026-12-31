import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem constExt_eq_ratMap_thm (k k' : Type*) [Field k] [Field k'] [CharZero k] [Algebra k k']
    (g : RatFunc k) : constExt k k' g = ratMap k' g := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [constExt, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

theorem ext_constExt_C (k k' : Type*) [Field k] [Field k'] [Algebra k k'] (c : k) :
    constExt k k' (algebraMap k (RatFunc k) c) = algebraMap k' (RatFunc k') (algebraMap k k' c) := by
  have h : algebraMap k (RatFunc k) c =
      algebraMap k[X] (RatFunc k) (Polynomial.C c) / algebraMap k[X] (RatFunc k) 1 := by
    rw [map_one, div_one]
    rfl
  rw [h, constExt, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div,
    Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_one, map_one, div_one]
  rfl

theorem ext_val_lt_one_iff {L : Type*} [Field L] (A : ValuationSubring L) {x : L} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

theorem ext_val_le_iff {L : Type*} [Field L] (A : ValuationSubring L) {y : L} (hy : y ≠ 0)
    (x : L) : A.valuation x ≤ A.valuation y ↔ x / y ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]

section ConstExt

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem ext_mem_over {ι : F →+* F'} {V' : Place k' F'} {V : Place k F} (h : Over ι V' V)
    (f : F) : ι f ∈ V'.1 ↔ f ∈ V.1 := by
  have h' : V'.1.comap ι = V.1 := h
  rw [← h', ValuationSubring.mem_comap]

theorem valuation_lt_one_over_thm {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    {V : Place k F} (h : Over ι V' V) (f : F) :
    V'.1.valuation (ι f) < 1 ↔ V.1.valuation f < 1 := by
  by_cases hf : f = 0
  · subst hf
    simp
  rw [ext_val_lt_one_iff _ ((map_ne_zero ι).2 hf), ext_val_lt_one_iff _ hf, ← map_inv₀,
    ext_mem_over h]

theorem valuation_le_pow_over_thm {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    {V : Place k F} (h : Over ι V' V) {t : F} (ht : IsUnif V t) (f : F) (n : ℕ) :
    V'.1.valuation (ι f) ≤ V'.1.valuation (ι t) ^ n ↔ V.1.valuation f ≤ V.1.valuation t ^ n := by
  have htn : t ^ n ≠ 0 := pow_ne_zero n ht.1
  rw [← map_pow, ← map_pow, ← map_pow, ext_val_le_iff _ ((map_ne_zero ι).2 htn),
    ext_val_le_iff _ htn, ← map_div₀, ext_mem_over h]

end ConstExt

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
