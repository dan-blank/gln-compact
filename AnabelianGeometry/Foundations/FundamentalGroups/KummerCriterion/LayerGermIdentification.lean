import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Uniformizers

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {l n s : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i)) (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)

abbrev layerFamily (i : ℕ) : Type :=
  ↥(FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))

instance instAlgebra_layerFamily (i : ℕ) : Algebra (k i) (layerFamily (A := A) (l := l) S P j i) :=
  ((algebraMap (L i) _).comp (algebraMap (k i) (L i))).toAlgebra

instance instField_layerFamily (i : ℕ) : Field (layerFamily (A := A) (l := l) S P j i) := inferInstance

instance instCommRing_pi_layerFamily : CommRing (∀ i, layerFamily (A := A) (l := l) S P j i) := Pi.commRing

variable (Sf : Type) [Field Sf] [Algebra (UP U k) Sf]
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

abbrev limitLayerField : Type := ↥(FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))

end UltralimitFunctionField
end G
end PadicSections
