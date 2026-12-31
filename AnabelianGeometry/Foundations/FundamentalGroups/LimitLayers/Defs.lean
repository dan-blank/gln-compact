import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

abbrev FrattiniLayerField (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
    (S : Set (HPlace K F)) : IntermediateField F (twT K F E l S) :=
  IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def FramedCurveLimitHypotheses : Prop :=
  Std (k := k) (L := L) g ∧ p.Prime ∧ (∀ i, CharP (k i) p) ∧ (∀ i, V.IsAlgebraicOverFiniteField (k i)) ∧ l.Prime ∧
  (∀ i, (l : k i) ≠ 0) ∧ 2 ≤ n ∧ (∀ i, IsAlgClosed (A i) ∧ Algebra.IsAlgebraic (L i) (A i)) ∧
  (∀ i, Function.Injective (fun c => S c i) ∧ twHypS (Set.range fun c => S c i) ∧
    Function.Surjective (nu i) ∧
    (nu i).ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m ∧
    IsPrimitiveRoot (ze i) (l ^ b)) ∧
  Set.range iota = BoundedDegreeClasses (k := k) U ∧
  (∀ P (x : Sf), x ∈ (pl P).1 ↔ iota x ∈ limitPlaceSet (U := U) P) ∧ Function.Surjective pl ∧
  (∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i) ∧ IsAlgClosed As ∧ Algebra.IsAlgebraic Sf As

def IsEmb (J : As →+* UP U A) : Prop :=
  ∀ x : Sf, J (algebraMap Sf As x) = algebraMap (UP U L) (UP U A) (iota x)

abbrev Sst : Set (HPlace (UP U k) Sf) := Set.range fun c => pl (S c)

def IsLimNu (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q) : Prop :=
  IsEmb Sf iota As J ∧ Function.Surjective nuL ∧
  nuL.ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl)) l m ∧
  ∀ (gL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl)) (gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)),
    (∀ᶠ i in (U : Filter ℕ), nu i (gi i) = nuL gL) →
    ∀ (y : twT (UP U k) Sf As l (Sst S Sf pl)) (yi : ∀ i, twT (k i) (L i) (A i) l (Set.range fun c => S c i)),
      y ∈ FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl) →
      (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l m (Set.range fun c => S c i)) →
      J (y : As) = mk U (fun i => (yi i : A i)) →
      J ((gL y : twT (UP U k) Sf As l (Sst S Sf pl)) : As) = mk U (fun i => ((gi i (yi i) : twT (k i) (L i) (A i) l _) : A i))

end UltralimitFunctionField
end G
end PadicSections
