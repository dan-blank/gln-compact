import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open KummerReductionSourceData

theorem comap_mem_of_isConstantBaseChange (k K : Type) [Field k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (h : IsConstantBaseChange k K Q F ι s) (V : B.HPlace (AlgebraicClosure k) F) :
    V.1.comap ι ∈ PlacesOverSubfield (K := K) k := by
  refine ⟨fun htop => V.2.2 ?_, fun a => ?_⟩
  · have : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) ≤
        { carrier := V.1, mul_mem' := fun ha hb => V.1.mul_mem _ _ ha hb,
          add_mem' := fun ha hb => V.1.add_mem _ _ ha hb,
          algebraMap_mem' := fun c => V.2.1 c } := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ V.1.comap ι := by rw [htop]; exact ValuationSubring.mem_top _
      exact hx
    rw [h.2.1] at this
    exact eq_top_iff.2 fun y _ => this (Algebra.mem_top (x := y))
  · rw [ValuationSubring.mem_comap]
    rw [h.1 a]
    exact V.2.1 _


end ConstantBaseChange
end G
end PadicSections
