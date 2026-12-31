import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part01
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
open IntermediateField
theorem exists_eq_algebraMap_mul_of_pow_eq_pow {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {p : ℕ} (hp : 0 < p) {x y : K} (h : x ^ p = y ^ p) (z : y ≠ 0) : ∃ c : k, x = algebraMap k K c * y := by
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k (x / y) (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (IsIntegral.of_pow hp (by
    rw [div_pow, h, div_self (pow_ne_zero _ z)]; exact isIntegral_one))))
  exact ⟨c, by rw [e, div_mul_cancel₀ _ z]⟩
theorem trdeg_eq_of_isAlgebraic_tower (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    (Algebra.IsAlgebraic K L → Algebra.trdeg k K = Algebra.trdeg k L) ∧ (Algebra.IsAlgebraic k K → Algebra.trdeg K L = Algebra.trdeg k L) :=
  ⟨fun _ => by rw [← trdeg_add_eq k K (A := L), trdeg_eq_zero (R := K), add_zero], fun _ => by rw [← trdeg_add_eq k K (A := L), trdeg_eq_zero (R := k), zero_add]⟩
end ProPGrothendieck.MarkedExtensions₂
