import Mathlib
import AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_eq_of_isUnif₉ {V : HPlace k F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem mem_riemannRochSpace_iff_inL₃ {D : HDiv k F} {f : F} : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro hf
    unfold LSp at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro V t _; simp
    | add x y _ _ hx hy =>
      intro V t ht
      exact (V.1.valuation.map_add x y).trans (max_le (hx V t ht) (hy V t ht))
    | smul c x _ hx =>
      intro V t ht
      rw [Algebra.smul_def, map_mul]
      have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      exact (mul_le_of_le_one_left' hc).trans (hx V t ht)
  · intro hf; exact Submodule.subset_span hf

end G
end PadicSections
