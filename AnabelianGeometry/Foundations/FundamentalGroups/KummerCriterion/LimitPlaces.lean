import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LayerGermIdentification
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.ValuationSubrings

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {l n s : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i)) (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)

instance instField_ultraproduct_layerFamily : Field (UP U (layerFamily (A := A) (l := l) S P j)) := instFieldUltraproduct U _

instance instAlgebra_ultraproduct_layerFamily : Algebra (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)) :=
  instAlgebraUltraproduct U (k := k) (L := layerFamily (A := A) (l := l) S P j)

instance instModule_ultraproduct_layerFamily : Module (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)) := Algebra.toModule

instance instMulAction_ultraproduct_layerFamily : MulAction (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)) :=
  (Module.toDistribMulAction (R := UP U k)).toMulAction

variable (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]
  (J : As →+* UP U A)
  (S' : IntermediateField (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)))
  (e : limitLayerField (l := l) S P j Sf pl As ≃+* S')

end UltralimitFunctionField
end G
end PadicSections
