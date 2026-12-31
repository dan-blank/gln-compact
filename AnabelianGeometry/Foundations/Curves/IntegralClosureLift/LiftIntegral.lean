import AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace IntegralLiftReduction

open FrobeniusLevelData FunctionFieldCuspElement

variable {X : FrobeniusLevelData}

abbrev B0 (X : FrobeniusLevelData) : Subalgebra X.Wk X.A := Algebra.adjoin X.Wk {X.Dt.y}

theorem red_mem_coordinateRing_of_mem (hX : X.IsFrobeniusLevelData) {b : X.A} (hb : b ∈ B0 X) : X.red b ∈ ReducedCoordinateRing X := by
  have hred := hX.2.2.2.2.2.2.2.2.2.2.2.1
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin rfl
  | algebraMap r => rw [hred]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

def phi (hX : X.IsFrobeniusLevelData) : B0 X →+* ReducedCoordinateRing X :=
  (X.red.comp (B0 X).val.toRingHom).codRestrict (ReducedCoordinateRing X) (fun b => red_mem_coordinateRing_of_mem hX b.2)

end IntegralLiftReduction
end Hzk
end G
end PadicSections
