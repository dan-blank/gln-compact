import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Functoriality.SmallRank.NumberFields.Landherr.HermitianPencil
section

open scoped NumberField TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.LandherrPencil

section val
variable {M : Type} [Field M] (V : Valuation M ℤᵐ⁰)
theorem valuation_eval_le_one {p : M[X]} (hp : ∀ i, V (p.coeff i) ≤ 1) {y : M} (hy : V y ≤ 1) : V (p.eval y) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact V.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hp i) (pow_le_one' hy i)

theorem valuation_root_monic_le_one {p : M[X]} (hm : p.Monic) (hp : ∀ i, V (p.coeff i) ≤ 1) {y : M} (hy : p.eval y = 0) :
    V y ≤ 1 := by
  obtain ⟨q, rfl, -, h⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap V.integer M)
    ((lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hp i⟩, rfl⟩) hm
  exact (Valuation.integer.integers V).mem_of_integral ⟨q, h, by rwa [eval₂_eq_eval_map]⟩

theorem vB {p : M[X]} (hp : ∀ i, V (p.coeff i) ≤ 1) {y : M} (hy : p.eval y = 0) (h : V y < 1)
    (hc : V (p.coeff 0) = 1 ∨ V (p.coeff 1) = 1) : V y = V (p.coeff 0) := by
  have e := congrArg (eval y) (divX_mul_X_add p)
  have e' := congrArg (eval y) (divX_mul_X_add p.divX)
  have h1 : V (p.divX.eval y) ≤ 1 := valuation_eval_le_one V (fun i => by rw [coeff_divX]; exact hp _) h.le
  have h2 : V (p.divX.divX.eval y) ≤ 1 := valuation_eval_le_one V (fun i => by rw [coeff_divX, coeff_divX]; exact hp _) h.le
  simp only [eval_add, eval_mul, eval_X, eval_C, hy, coeff_divX, zero_add] at e e'
  have h3 : V (p.coeff 0) = V (p.divX.eval y) * V y := by
    rw [← map_mul, eq_neg_of_add_eq_zero_right e, Valuation.map_neg]
  rcases hc with hc | hc
  · exact absurd (hc.symm.trans h3) (mul_lt_one_of_nonneg_of_lt_one_right h1 zero_le h).ne'
  rw [h3, ← e', Valuation.map_add_eq_of_lt_right, hc, one_mul]
  rw [hc, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right h2 zero_le h

theorem valuation_natCast_le_one₇ (m : ℕ) : V m ≤ 1 := (natCast_mem V.integer m :)

theorem valuation_eq_one_of_coprime {r m : ℕ} (h : r.Coprime m) (hm : V m < 1) : V r = 1 := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  by_contra hr
  have hr' := lt_of_le_of_ne (valuation_natCast_le_one₇ V r) hr
  have e' : (a : M) * r + b * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → M) e
  have : ∀ (a : ℤ) (x : M), V x < 1 → V (a * x) < 1 := fun a x hx => by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (intCast_mem V.integer a :) zero_le hx
  simpa [e'] using V.map_add_lt (this a _ hr') (this b _ hm)

theorem inv_int {ι : Type} [Fintype ι] [DecidableEq ι] {c : M} (hc : V c < 1) {o y : Matrix ι ι M}
    (ho : ∀ i j, V (o i j) ≤ 1) (hy : (1 + c • o) * y = 1) (i j : ι) : V (y i j) ≤ 1 := by
  obtain ⟨⟨p, q⟩, -, h⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι)) (fun p => V (y p.1 p.2))
    ⟨(i, j), Finset.mem_univ _⟩
  refine (h (i, j) (Finset.mem_univ _)).trans (not_lt.1 fun h1 => ?_)
  have e : y p q = (1 : Matrix ι ι M) p q - c * ∑ k, o p k * y k q := by
    rw [← hy, add_mul, one_mul, smul_mul_assoc]; simp [Matrix.mul_apply]
  have h2 : V (c * ∑ k, o p k * y k q) < V (y p q) := by
    rw [map_mul]
    refine (mul_le_mul_right (V.map_sum_le fun k _ => ?_) _).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_one.trans h1) hc)
    rw [map_mul]
    exact mul_le_of_le_one_of_le (ho p k) (h (k, q) (Finset.mem_univ _))
  have h3 : V ((1 : Matrix ι ι M) p q) < V (y p q) :=
    lt_of_le_of_lt (by rw [Matrix.one_apply]; split_ifs <;> simp) h1
  exact (V.map_sub_lt h3 h2).ne (congrArg V e).symm

theorem valuation_charpoly_coeff_le_one {ι : Type} [Fintype ι] [DecidableEq ι] {o : Matrix ι ι M} (ho : ∀ i j, V (o i j) ≤ 1) (k : ℕ) :
    V (o.charpoly.coeff k) ≤ 1 := by
  let o' : Matrix ι ι V.integer := fun i j => ⟨o i j, ho i j⟩
  rw [show o = o'.map V.integer.subtype from rfl, Matrix.charpoly_map, coeff_map]
  exact (o'.charpoly.coeff k).2
end val

theorem part (m D : ℕ) (hD : 0 < D) : ∃ r k, 0 < r ∧ r.Coprime m ∧ D ∣ r * m ^ k := by
  induction D using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1, 0, by simp⟩
  | prime p hp =>
    by_cases h : p ∣ m
    · exact ⟨1, 1, by simpa using h⟩
    · exact ⟨p, 0, hp.pos, hp.coprime_iff_not_dvd.2 h, by simp⟩
  | mul a b ha hb =>
    obtain ⟨r, k, h1, h2, h3⟩ := ha (Nat.pos_of_mul_pos_right hD)
    obtain ⟨r', k', h1', h2', h3'⟩ := hb (Nat.pos_of_mul_pos_left hD)
    exact ⟨r * r', k + k', mul_pos h1 h1', h2.mul_left h2', by
      rw [pow_add, mul_mul_mul_comm]; exact mul_dvd_mul h3 h3'⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

theorem den_poly (p : E[X]) : ∃ D : ℕ, 0 < D ∧ ∀ w : Pl E, w.valuation E D = 1 → ∀ i,
    w.valuation E (p.coeff i) ≤ 1 := by
  choose M h h' using fun i => den_E (p.coeff i)
  refine ⟨∏ i ∈ p.support, M i, Finset.prod_pos fun i _ => h i, fun w hw i => ?_⟩
  by_cases hi : i ∈ p.support
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem M hi
    rw [hc, Nat.cast_mul, map_mul] at hw
    have := w.valuation_le_one (K := E) (⟨_, h' i⟩ : 𝓞 E)
    change w.valuation E (M i • _) ≤ 1 at this
    rwa [nsmul_eq_mul, map_mul, eq_one_of_one_le_mul_left (valuation_natCast_le_one₇ _ _) (valuation_natCast_le_one₇ _ _) hw.ge, one_mul] at this
  · simp [notMem_support_iff.1 hi]

variable (n) in
def IsReducedCharpolyOf (x : B) (q : E[X]) : Prop := IsPrd n E ((1 : E) ⊗ₜ[E] x) q

include Z
variable {w : Pl E}
theorem mem_O (hw : w ∉ S) (x : LocalAlgebraAt B w) : x ∈ Z.F.O w ↔ ∀ i j, Valued.v (Z.F.ψ w hw x i j) ≤ 1 := by
  rw [← SetLike.mem_coe, Z.F.O_spl w hw]; rfl

theorem smul_mem_localOrder (hw : w ∉ S) {c : E} (hc : w.valuation E c ≤ 1) {x : LocalAlgebraAt B w} (hx : x ∈ Z.F.O w) :
    c • x ∈ Z.F.O w := by
  rw [mem_O Z hw] at *
  intro i j
  rw [← algebraMap_smul (Ew E w), map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, v_alg]
  exact mul_le_one' hc (hx i j)

end UnitaryTraceComparison.LandherrPencil
end
section

open scoped NumberField TensorProduct ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.LandherrPencil

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

theorem exK (x : B) : ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : FiniteDimensional E M)
    (ι : M →ₐ[E] B) (α : M), ι α = x ∧ Module.finrank E M = (minpoly E x).natDegree ∧
    ∀ m, ∃ p : E[X], ι m = aeval x p ∧ m = aeval α p := by
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  set p := minpoly E x with hp
  have : Fact (Irreducible p) := ⟨minpoly.irreducible hint⟩
  have hp0 : p ≠ 0 := minpoly.ne_zero hint
  let φ : AdjoinRoot p →ₐ[E] B := Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hp]
  have hφ : φ (AdjoinRoot.root p) = x := by
    change aeval x X = x
    simp
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, (AdjoinRoot.powerBasis hp0).finite, φ, _, hφ,
    (AdjoinRoot.powerBasis hp0).finrank, fun m => ?_⟩
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective m
  exact ⟨q, rfl, (AdjoinRoot.aeval_eq q).symm⟩

theorem exM {x : B} (hx : star x = x) : ∃ (M : Type) (_ : Field M) (_ : Algebra E M)
    (_ : FiniteDimensional E M) (_ : StarRing M) (_ : StarModule E M) (ι : M →ₐ[E] B) (α : M),
    ι α = x ∧ ∀ m, ι (star m) = star (ι m) := by
  obtain ⟨M, _, _, _, ι, α, h, -, h'⟩ := exK (E := E) x
  have hi : Function.Injective ι := ι.toRingHom.injective
  have : ∀ m, ∃ m', ι m' = star (ι m) := fun m => by
    obtain ⟨p, e, -⟩ := h' m
    rw [e]
    clear e
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by simp [ha, hb]⟩
    | monomial k c => exact ⟨star c • α ^ k, by simp [aeval_monomial, ← Algebra.smul_def, h, hx]⟩
  choose s hs using this
  let _ : StarRing M :=
    { star := s
      star_involutive := fun m => hi (by rw [hs, hs, star_star])
      star_mul := fun a b => hi (by simp only [map_mul, hs, star_mul])
      star_add := fun a b => hi (by simp only [map_add, hs, star_add]) }
  have hs' : ∀ m, ι (star m) = star (ι m) := hs
  exact ⟨M, _, _, ‹_›, _, ⟨fun c m => hi (by simp only [map_smul, hs', star_smul])⟩, ι, α, h, hs'⟩

variable (Z : Setup n B C S)
include Z

end UnitaryTraceComparison.LandherrPencil
end
