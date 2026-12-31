import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part07
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants k V)
include h
theorem mxE_aeval {b : F} {β : k} (e : mxE V b β) (f : k[X]) : mxE V (aeval b f) (f.eval β) := by
  induction f using Polynomial.induction_on with
  | C a => simp [mxE]
  | add f g i j => rw [map_add, eval_add]; exact place_valuation_add_sub_lt_one i j
  | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, eval_mul, aeval_X, eval_X]; exact place_valuation_mul_sub_lt_one h i e
theorem valueAtPlace_prod {I : Type} (s : Finset I) {f : I → F} {g : I → k} (e : ∀ i, mxE V (f i) (g i)) : mxE V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [mxE]
  | insert a s n i => rw [Finset.prod_insert n, Finset.prod_insert n]; exact place_valuation_mul_sub_lt_one h (e a) i
theorem valuation_algebraMap_eq_one_of_ne_zero {c : k} (c0 : c ≠ 0) : V.valuation (algebraMap k F c) = 1 := ((V.valuation_le_one_iff _).2 (place_algebraMap_mem h c)).eq_of_not_lt fun l => c0 (place_residue_unique (x := algebraMap k F c) h (by simp) (by simpa using l))
theorem valuation_eq_one_of_value_ne_zero₇ {a : F} {c : k} (e : mxE V a c) (c0 : c ≠ 0) : V.valuation a = 1 := (V.valuation.map_eq_of_sub_lt (by rwa [valuation_algebraMap_eq_one_of_ne_zero h c0])).trans (valuation_algebraMap_eq_one_of_ne_zero h c0)
omit h in
theorem valueAtPlace_sub {a b : F} {c d : k} (e : mxE V a c) (f : mxE V b d) : mxE V (a - b) (c - d) := by
  rw [mxE, map_sub (algebraMap k F), sub_sub_sub_comm]; exact V.valuation.map_sub_lt e f
end
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {O : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t a b y : T.KK} {V V' : ValuationSubring T.KK} {c : Qb p}
variable (H : mxH T v O P t)
include H
variable [Fintype (Y.Q ⧸ O)]
end ProPGrothendieck.CurveTowers.O
