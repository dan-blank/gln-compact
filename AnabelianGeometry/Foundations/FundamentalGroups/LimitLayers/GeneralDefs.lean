import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def FramedCurveLimitHypothesesGeneral : Prop :=
  Std (k := k) (L := L) g ∧ p.Prime ∧ (∀ i, CharP (k i) p) ∧ (∀ i, V.IsAlgebraicOverFiniteField (k i)) ∧ l.Prime ∧
  (∀ i, (l : k i) ≠ 0) ∧ (∀ i, IsAlgClosed (A i) ∧ Algebra.IsAlgebraic (L i) (A i)) ∧
  (∀ i, Function.Injective (fun c => S c i) ∧ twHypS (Set.range fun c => S c i) ∧
    Function.Surjective (nu i) ∧
    (nu i).ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m ∧
    IsPrimitiveRoot (ze i) (l ^ b)) ∧
  Set.range iota = BoundedDegreeClasses (k := k) U ∧
  (∀ P (x : Sf), x ∈ (pl P).1 ↔ iota x ∈ limitPlaceSet (U := U) P) ∧ Function.Surjective pl ∧
  (∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i) ∧ IsAlgClosed As ∧ Algebra.IsAlgebraic Sf As

end UltralimitFunctionField
end G
end PadicSections
