import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.StructureConstants

noncomputable section

universe u

namespace PadicSections
namespace V

open B Classical

namespace SinglePoleData

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (C : SinglePoleData L FL)

theorem gen : IntermediateField.adjoin L (insert C.x (Set.range C.om)) = ⊤ := by
  set E := IntermediateField.adjoin L (insert C.x (Set.range C.om)) with hE
  have hxE : C.x ∈ E := IntermediateField.subset_adjoin L _ (Set.mem_insert _ _)
  have hW : C.W ≤ E.toSubalgebra.toSubmodule := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, rfl⟩
    exact E.mul_mem (_root_.pow_mem hxE q.1)
      (IntermediateField.subset_adjoin L _ (Set.mem_insert_of_mem _ ⟨q.2, rfl⟩))
  have hS : Algebra.adjoin L ({C.x} : Set FL) ≤ E.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hxE)
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨y, hyS, hy0, hyf⟩ := C.frac f
  have h1 : y * f ∈ E := hW (C.A0_le hyf)
  have h2 : y ∈ E := hS hyS
  have := E.div_mem h1 h2
  rwa [mul_div_cancel_left₀ _ hy0] at this

def tab : IntegralClosureTable L FL where
  m := C.m
  x := C.x
  om := C.om
  d := C.d
  c := C.cc
  deg := C.deg
  rel := ⟨C.omega_zero_eq_one, C.cc_rel⟩
  indep := C.indep
  gen := C.gen
  full := fun _ hf => C.A0_le (C.int_mem hf)

end SinglePoleData

theorem mem_regularAwayFromPlace_of_isIntegral {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (P : HPlace L FL)
    {x : FL} (hx : x ∈ RegularAwayFromPlace P) {f : FL}
    (hf : IsIntegral (Algebra.adjoin L ({x} : Set FL)) f) : f ∈ RegularAwayFromPlace P := by
  intro V hV
  obtain ⟨p, hp, hpf⟩ := hf
  let S := Algebra.adjoin L ({x} : Set FL)
  have hS : ∀ s ∈ S, s ∈ V.1 := fun s hs =>
    (Algebra.adjoin_le (R := L) (S := SinglePoleData.placeSubalgebra₄ V)
      (Set.singleton_subset_iff.2 (hx V hV))) hs
  let φ : S →+* V.1 := Subring.inclusion (show S.toSubring ≤ V.1.toSubring from fun s hs => hS s hs)
  have hV : IsIntegral V.1 f := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap V.1 FL).comp φ = algebraMap S FL := by ext; rfl
    rw [e]; exact hpf
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V.1) (K := FL)).1 hV
  exact y.2

end V
end PadicSections

namespace PadicSections
namespace V

open B

theorem exists_mul_mem_regularAwayFromPlace {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (P : HPlace L FL)
    {x : FL} (hx : x ∈ RegularAwayFromPlace P)
    (hA : Algebra.IsAlgebraic (IntermediateField.adjoin L {x}) FL) (f : FL) :
    ∃ y ∈ Algebra.adjoin L ({x} : Set FL), y ≠ 0 ∧ y * f ∈ RegularAwayFromPlace P := by
  open IntermediateField.algebraAdjoinAdjoin in
  have h1 : IsAlgebraic (Algebra.adjoin L ({x} : Set FL)) f :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin L ({x} : Set FL))
      (IntermediateField.adjoin L ({x} : Set FL)) FL).2 (hA.isAlgebraic f)
  obtain ⟨y, hy0, hyi⟩ := h1.exists_integral_multiple
  refine ⟨y, y.2, fun h => hy0 (Subtype.ext h), ?_⟩
  have := mem_regularAwayFromPlace_of_isIntegral P hx hyi
  rwa [Subalgebra.smul_def] at this

end V
end PadicSections
