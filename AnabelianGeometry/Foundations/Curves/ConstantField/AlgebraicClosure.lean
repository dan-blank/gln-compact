import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.SubgroupTowers
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Curves.ConstantField.FrobeniusFixedSubfield

noncomputable section
namespace PadicSections
namespace G
namespace ConstantsAlgebraicClosure

open ConstantElementsSubfield

section Alg
variable {ka Om : Type} [Field ka] [Finite ka] [Field Om] [Algebra ka Om]

theorem mem_const_of_int {x : Om} (hx : IsIntegral ka x) : x ∈ constSet ka Om := by
  have : FiniteDimensional ka (IntermediateField.adjoin ka {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have : Finite (IntermediateField.adjoin ka {x}) := Module.finite_of_finite ka
  letI := Fintype.ofFinite ka
  letI := Fintype.ofFinite (IntermediateField.adjoin ka {x})
  refine ⟨Module.finrank ka (IntermediateField.adjoin ka {x}), Module.finrank_pos, ?_⟩
  have h := FiniteField.pow_card
    (⟨x, IntermediateField.mem_adjoin_simple_self ka x⟩ : IntermediateField.adjoin ka {x})
  rw [Module.card_eq_pow_finrank (K := ka), ← Nat.card_eq_fintype_card] at h
  exact congrArg Subtype.val h

theorem int_of_mem_const {x : Om} (hx : x ∈ constSet ka Om) : IsIntegral ka x := by
  obtain ⟨n, hn, h⟩ := hx
  refine IsAlgebraic.isIntegral ⟨Polynomial.X ^ (Nat.card ka ^ n) - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero ka (by omega) Finite.one_lt_card, ?_⟩
  simp [h]

theorem const_eq_algCl : (constSet ka Om) = (algebraicClosure ka Om : Set Om) := by
  ext x
  exact ⟨fun h => int_of_mem_const h, fun h => mem_const_of_int h⟩

end Alg

end ConstantsAlgebraicClosure
end G
end PadicSections
