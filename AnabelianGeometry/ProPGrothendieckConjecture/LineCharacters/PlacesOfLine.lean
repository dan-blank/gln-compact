import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open Polynomial IntermediateField ProPGrothendieck.FinitelyGeneratedFields

variable {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω] [IsAlgClosed A]

theorem adjoin_simple_induction_linear (u : Ω) (P : Ω → Prop) (h1 : ∀ c, P (algebraMap A Ω c)) (h2 : ∀ c, P (u + algebraMap A Ω c))
    (h3 : ∀ x y, P x → P y → P (x * y)) (h4 : ∀ x, P x → P x⁻¹) (x : Ω) (hx : x ∈ A⟮u⟯) : P x := by
  have k : ∀ f : A[X], P (aeval u f) := fun f => by
    have hf : f.Splits := IsAlgClosed.splits f
    unfold Splits at hf
    induction hf using Submonoid.closure_induction with
    | mem g hg =>
      rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · simpa using h1 a
      · simpa using h2 a
    | one => simpa using h1 1
    | mul f g _ _ a b => rw [map_mul]; exact h3 _ _ a b
  obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff A _).1 hx
  rw [div_eq_mul_inv]
  exact h3 _ _ (k f) (h4 _ (k g))

theorem transcendental_of_forall_algebraMap_ne {x : Ω} (h : ∀ a, algebraMap A Ω a ≠ x) : Transcendental A x := fun e => by
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one A x
    (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible e.isIntegral))
  exact h a ha

theorem isAlgebraic_adjoin_simple_of_trdeg_le_one (hd : Algebra.trdeg A Ω ≤ 1) {x : Ω} (h : ∀ a, algebraMap A Ω a ≠ x) : Algebra.IsAlgebraic A⟮x⟯ Ω := by
  have h1 : AlgebraicIndependent A fun _ : Unit => x := (algebraicIndependent_unique_type_iff).2 (transcendental_of_forall_algebraMap_ne h)
  have h2 := (h1.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hd)).isAlgebraic_field
  rwa [Set.range_const] at h2

variable (V : ValuationSubring Ω) (hA : ∀ c : A, algebraMap A Ω c ∈ V)
include hA

omit [IsAlgClosed A] in
theorem valuation_algebraMap_const_eq_one {c : A} (hc : c ≠ 0) : V.valuation (algebraMap A Ω c) = 1 :=
  valuation_eq_one_of_mem_of_inv_mem₉ V ((_root_.map_ne_zero _).2 hc) (hA c) (by rw [← map_inv₀]; exact hA _)

omit [IsAlgClosed A] in
theorem valuation_add_algebraMap_eq_one {u : Ω} (hu : V.valuation u < 1) {c : A} (hc : c ≠ 0) : V.valuation (u + algebraMap A Ω c) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ (by rwa [valuation_algebraMap_const_eq_one V hA hc]), valuation_algebraMap_const_eq_one V hA hc]

end ProPGrothendieck.FreeGroupTowers
