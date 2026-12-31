import Mathlib
import AnabelianGeometry.Foundations.WildCovers.Frame.Defs
import AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Defs

namespace PadicSections
namespace H

open PadicSections.B PadicSections.Y

variable {q : ℕ} [Fact q.Prime] {C : WildCurveFrame q}

def ArtinSchreierPlacesDegreeOne : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q]
    [IsDomain (ArtinSchreierRing q k)], q ≠ 2 → ∀ P : HPlace k (ArtinSchreierFunctionField q k), P.deg = 1

def ArtinSchreierUniquePole : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q]
    [IsDomain (ArtinSchreierRing q k)], q ≠ 2 → ∃ P : HPlace k (ArtinSchreierFunctionField q k), ArtinSchreierBaseCoord q k ∉ P.1 ∧
      ∀ P' : HPlace k (ArtinSchreierFunctionField q k), ArtinSchreierBaseCoord q k ∉ P'.1 → P' = P

end H
end PadicSections
