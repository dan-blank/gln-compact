import Mathlib
import AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.ConstantResidue

namespace PadicSections
namespace G

open B Polynomial

theorem isAlgebraic_adjoin_of_trdeg_le_one₂ {K' F : Type} [Field K'] [Field F] [Algebra K' F]
    (h2 : Algebra.trdeg K' F ≤ 1) {s : F} (hs : Transcendental K' s) (a : F) :
    IsAlgebraic (Algebra.adjoin K' ({s} : Set F)) a := by
  have hi : AlgebraicIndependent K' (fun _ : PUnit.{1} => s) :=
    algebraicIndependent_unique_type_iff.2 hs
  have hb : IsTranscendenceBasis K' (fun _ : PUnit.{1} => s) :=
    hi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [Cardinal.mk_punit]; exact h2)
  have h3 := hb.isAlgebraic
  rw [Set.range_const] at h3
  exact h3.isAlgebraic a

theorem trdeg_le_one_of_isFunField {k L : Type} [Field k] [Field L] [Algebra k L] (hF : IsFunField k L) :
    Algebra.trdeg k L ≤ 1 := by
  obtain ⟨x, -, halg⟩ := hF.2.1
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set L)) L :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 halg
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set L)
  rwa [Cardinal.mk_singleton] at this

theorem trdeg_le_one_of_isAlgebraic {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    [Algebra L M] [IsScalarTower k L M] (hF : IsFunField k L) [Algebra.IsAlgebraic L M] :
    Algebra.trdeg k M ≤ 1 := by
  have h := trdeg_add_eq k L (A := M)
  rw [trdeg_eq_zero (R := L) (A := M), add_zero] at h
  rw [← h]
  exact trdeg_le_one_of_isFunField hF

end G
end PadicSections
