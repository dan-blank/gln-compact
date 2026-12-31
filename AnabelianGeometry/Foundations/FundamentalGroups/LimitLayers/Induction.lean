import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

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

def TowerGaloisKummerGenerated : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ) (S : Set (HPlace K F)),
    IsAlgClosed K → IsFunField K F → IsAlgClosed E → Algebra.IsAlgebraic F E → l.Prime → (l : K) ≠ 0 →
    S.Finite →
    IsGalois F (twT K F E l S) ∧ ∀ j : ℕ,
      FrattiniLayerField K F E l (j + 1) S = IntermediateField.adjoin F {y : twT K F E l S | y ^ l ∈ FrattiniLayerField K F E l j S}

end UltralimitFunctionField
end G
end PadicSections
