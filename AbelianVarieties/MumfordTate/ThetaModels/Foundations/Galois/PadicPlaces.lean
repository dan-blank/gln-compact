import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.AlgebraicNumbers
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Computability.ClosureRules

namespace Abc.Galois.Place

open NumberField IsDedekindDomain WithZero
section Ultra
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {a b : Ω} {c : ℝ}

theorem ultrametric_add_lt (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem norm_le_one_of_isIntegral (hx : IsIntegral ℤ a) : ‖a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := Ω))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

end Ultra

variable {p : ℕ} [hp : Fact p.Prime]

variable {k : Type} [Field k] [NumberField k] (ι : k →+* PadicAlgCl p)

omit [NumberField k] in
theorem norm_embedding_integer_le_one (x : 𝓞 k) : ‖ι x‖ ≤ 1 :=
  norm_le_one_of_isIntegral (x.isIntegral_coe.map ι.toIntAlgHom)

end Abc.Galois.Place

namespace Abc.Galois.Place

open NumberField IntermediateField
variable {p : ℕ} [hp : Fact p.Prime] {e : AlgNumbers →+* PadicAlgCl p}

variable (e) in
def primeOfPlace : Ideal (𝓞 AlgNumbers) where
  carrier := {x | ‖e x‖ < 1}
  add_mem' := fun {a b} ha hb => by
    change ‖e ((a + b : 𝓞 AlgNumbers) : AlgNumbers)‖ < 1
    push_cast
    rw [map_add]
    exact ultrametric_add_lt ha hb
  zero_mem' := by simp
  smul_mem' := fun a b hb => by
    change ‖e ((a * b : 𝓞 AlgNumbers) : AlgNumbers)‖ < 1
    push_cast
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_embedding_integer_le_one e a)
      (norm_nonneg _) hb

instance : (primeOfPlace e).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
  · have : ‖e ((1 : 𝓞 AlgNumbers) : AlgNumbers)‖ < 1 := h
    simp at this
  · have h1 : ‖e ((a * b : 𝓞 AlgNumbers) : AlgNumbers)‖ < 1 := h
    push_cast at h1
    rw [map_mul, norm_mul] at h1
    by_contra h2
    have ⟨h3, h4⟩ := not_or.1 h2
    exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))

end Abc.Galois.Place
