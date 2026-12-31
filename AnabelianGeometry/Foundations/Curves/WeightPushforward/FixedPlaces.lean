import Mathlib
import AnabelianGeometry.Foundations.Curves.KummerTrace.AutomorphismAction
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlacesOfIterates

open B HR

section Push

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem mem_push_iter (s : ConstantPreservingAut₃ K F) (j : ℕ) (V : HPlace K F) (a : F) :
    a ∈ ((HPlace.push s)^[j] V).1 ↔ (⇑s.σ.symm)^[j] a ∈ V.1 := by
  induction j generalizing V a with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']
    rfl

end Push

section Roots

theorem exists_embedding_map_roots_eq_complex_roots (P : Polynomial ℤ) (hP : P.Monic) : ∃ ι : Qb →+* ℂ, Function.Injective ι ∧
    (P.map (Int.castRingHom Qb)).roots.map ι = (P.map (Int.castRingHom ℂ)).roots := by
  haveI : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  let ι : Qb →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom
  refine ⟨ι, ι.injective, ?_⟩
  have hm : (P.map (Int.castRingHom Qb)).Monic := hP.map _
  have hc : Multiset.card (P.map (Int.castRingHom Qb)).roots = (P.map (Int.castRingHom Qb)).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have h := hm.roots_map_of_card_eq_natDegree (f := ι) hc
  rw [h, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

end Roots

end FixedPlacesOfIterates
end G
end PadicSections
