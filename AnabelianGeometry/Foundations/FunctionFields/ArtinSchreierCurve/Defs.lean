import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule

namespace PadicSections
namespace H

open PadicSections.B

abbrev ArtinSchreierRing (q : ℕ) (k : Type) [Field k] : Type :=
  AdjoinRoot (Polynomial.X ^ q - Polynomial.X - Polynomial.C (Polynomial.X ^ 2) :
    Polynomial (Polynomial k))

abbrev ArtinSchreierFunctionField (q : ℕ) (k : Type) [Field k] : Type := FractionRing (ArtinSchreierRing q k)

noncomputable def ArtinSchreierRoot (q : ℕ) (k : Type) [Field k] : ArtinSchreierFunctionField q k :=
  algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) (AdjoinRoot.root _)

noncomputable def ArtinSchreierBaseCoord (q : ℕ) (k : Type) [Field k] : ArtinSchreierFunctionField q k :=
  algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) (AdjoinRoot.of _ Polynomial.X)

def ArtinSchreierIsFunctionField : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q] [IsDomain (ArtinSchreierRing q k)],
    q ≠ 2 → IsFunField k (ArtinSchreierFunctionField q k)

def ArtinSchreierGenusFormula : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q] [IsDomain (ArtinSchreierRing q k)],
    q ≠ 2 → IsGenus k (ArtinSchreierFunctionField q k) (((q : ℤ) - 1) / 2)

end H
end PadicSections
