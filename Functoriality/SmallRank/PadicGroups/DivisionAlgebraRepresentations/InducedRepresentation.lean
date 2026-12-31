import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B)
noncomputable def dv (n : ℕ) (y : (LocalAlgebraAt B w)ˣ) : ℤ := -WithZero.log (Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w)))
include N
theorem valuation_reducedNorm_mul (x y : LocalAlgebraAt B w) : Valued.v (reducedNorm₂ n (Ew E w) (x * y)) =
    Valued.v (reducedNorm₂ n (Ew E w) x) * Valued.v (reducedNorm₂ n (Ew E w) y) := by rw [N.mul, map_mul]
theorem valuation_reducedNorm_eq_exp_neg_order (y : (LocalAlgebraAt B w)ˣ) : Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w)) = WithZero.exp (-dv n y) := by
  have := valuation_reducedNorm_mul N (y : LocalAlgebraAt B w) (y⁻¹ : (LocalAlgebraAt B w)ˣ)
  rw [Units.mul_inv, N.one, map_one] at this
  rw [dv, neg_neg, WithZero.exp_log (left_ne_zero_of_mul_eq_one this.symm)]
theorem reducedNormOrder_eq_of_valuation {y : (LocalAlgebraAt B w)ˣ} {a : ℤ} (h : Valued.v (reducedNorm₂ n (Ew E w) (y : LocalAlgebraAt B w)) = WithZero.exp (-a)) :
    dv n y = a := by rw [dv, h]; simp
theorem reducedNormOrder_mul (x y : (LocalAlgebraAt B w)ˣ) : dv n (x * y) = dv n x + dv n y :=
  reducedNormOrder_eq_of_valuation N (by rw [Units.val_mul, valuation_reducedNorm_mul N, valuation_reducedNorm_eq_exp_neg_order N, valuation_reducedNorm_eq_exp_neg_order N, ← WithZero.exp_add, neg_add])
theorem reducedNormOrder_one : dv n (1 : (LocalAlgebraAt B w)ˣ) = 0 := by simpa using reducedNormOrder_mul N (1 : (LocalAlgebraAt B w)ˣ) 1
theorem reducedNormOrder_inv (x : (LocalAlgebraAt B w)ˣ) : dv n x⁻¹ = -dv n x := by
  have := reducedNormOrder_mul N x x⁻¹
  rw [mul_inv_cancel, reducedNormOrder_one N] at this; omega
variable (L : LocDiv n B w)
theorem reducedNormOrder_uniformiser_pow (j : ℕ) : dv n (L.P ^ j) = j := by
  induction j with
  | zero => simpa using reducedNormOrder_one N
  | succ j ih => rw [pow_succ, reducedNormOrder_mul N, ih, reducedNormOrder_eq_of_valuation N L.unif]; simp
theorem reducedNormOrder_pow_inv_mul_mul_pow (i j : ℕ) (g : (LocalAlgebraAt B w)ˣ) : dv n ((L.P ^ i)⁻¹ * g * L.P ^ j) = dv n g + j - i := by
  rw [reducedNormOrder_mul N, reducedNormOrder_mul N, reducedNormOrder_inv N, reducedNormOrder_uniformiser_pow N, reducedNormOrder_uniformiser_pow N]; ring
omit N in
theorem red_ne {x : L.O} : L.red x ≠ 0 ↔ Valued.v (reducedNorm₂ n (Ew E w) (x : LocalAlgebraAt B w)) = 1 :=
  ⟨fun hx => le_antisymm ((L.mem _).1 x.2) (not_lt.1 fun h => hx ((L.ker x).2 h)),
    fun h c => ((L.ker x).1 c).ne h⟩
variable {L} {ϖ : (Ew E w)ˣ} (hϖ : Valued.v (ϖ : Ew E w) = WithZero.exp (-1 : ℤ))
include hϖ
variable (hn : 0 < n) {R : Type} [CommRing R] (η : L.κ →* R)
include hn
omit hϖ in
theorem conj_red (g : (LocalAlgebraAt B w)ˣ) (x : L.O) (e : (g : LocalAlgebraAt B w) = x) (hx : L.red x ≠ 0) (j : ℕ) :
    ∃ y : L.O, (((L.P ^ j)⁻¹ * g * L.P ^ j : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) = y ∧
      L.red y = L.red x ^ Ideal.absNorm w.asIdeal ^ ((n - 1) * L.s * j) := by
  induction j with
  | zero => exact ⟨x, by simpa using e, by simp⟩
  | succ j ih =>
    obtain ⟨y, a, b⟩ := ih
    have d0 : dv n g = 0 := reducedNormOrder_eq_of_valuation N (by rw [e, (red_ne L).1 hx]; simp)
    have p : (((L.P ^ (j + 1))⁻¹ * g * L.P ^ (j + 1) : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ L.O :=
      (L.mem _).2 (by rw [valuation_reducedNorm_eq_exp_neg_order N, reducedNormOrder_pow_inv_mul_mul_pow N, d0]; simp)
    refine ⟨⟨_, p⟩, rfl, ?_⟩
    have := L.frob ⟨_, p⟩ y (by
      rw [← a, ← Units.val_mul, ← Units.val_mul]; congr 1; rw [pow_succ]; group)
    generalize L.red ⟨_, p⟩ = z at this ⊢
    rw [mul_add, pow_add, pow_mul, ← b, this, ← pow_mul, ← pow_add, mul_one]
    rw [show L.s + (n - 1) * L.s = n * L.s by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp; ring,
      pow_mul, ← L.card, FiniteField.pow_card_pow]
omit hϖ hn in
theorem reducedNorm_eq_neg_one_pow_mul_coeff_zero {x : LocalAlgebraAt B w} {q} (h : IsPrd n (Ew E w) x q) : reducedNorm₂ n (Ew E w) x = (-1) ^ n * q.coeff 0 := by
  have e : ∃ q, IsPrd n (Ew E w) x q := ⟨q, h⟩
  rw [reducedNorm₂, dif_pos e, N.uniq _ _ _ _ (Classical.choose_spec e) h]
omit hϖ hn in
theorem isUnit_of_reducedNorm_ne_zero {x : LocalAlgebraAt B w} (h : reducedNorm₂ n (Ew E w) x ≠ 0) : IsUnit x := by
  obtain ⟨q, hq⟩ := N.ex _ x
  have h0 : q.coeff 0 ≠ 0 := fun c => h (by rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero N hq, c, mul_zero])
  have := N.root _ x q hq
  rw [← q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  have c : Commute x (-aeval x q.divX) := by
    simpa using ((Commute.all X q.divX).map (aeval x)).neg_right
  exact (c.isUnit_mul_iff.1 (by rw [mul_neg, this]; exact (Ne.isUnit h0).map _)).1
omit hϖ hn in
theorem ex_unit (x : L.O) (h : L.red x ≠ 0) : ∃ g : (LocalAlgebraAt B w)ˣ, (g : LocalAlgebraAt B w) = x :=
  isUnit_of_reducedNorm_ne_zero N fun c => by simpa [c] using (red_ne L).1 h
end

end DefiniteUnitaryGroup
