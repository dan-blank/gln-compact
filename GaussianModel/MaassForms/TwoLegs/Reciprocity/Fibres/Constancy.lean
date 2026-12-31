import GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Sections
import GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Set Rules Frozen
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Crossings (intervalSlab)

variable {L Ω Ω' : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Tensor Ω'] {Z Z' : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {c' : GaussianFoundations.Curve L Z'}
  {q : Motives.Onto Z Z'} {ι : Type} [Finite ι] {X : L.Sub ι} {O : Set Z} {ℓ : ℕ}

variable (c c' q) in
structure Subcurve : Prop where
  const : c'.C = c.C
  alg_iff {ι : Type} [Finite ι] {X : L.Sub ι} : c'.Alg X ↔ c.Alg X ∧ ∀ g, q g = 1 → c.tr g X = X
  tr {ι : Type} [Finite ι] {X : L.Sub ι} (z) : c'.Alg X → c'.tr (q z) X = c.tr z X

namespace Subcurve
variable (h : Subcurve c c' q) (x : c.Valued Ω)

def restrict : c'.Valued Ω := x.restrict (fun _ _ _ => c'.alg_of_const) (h.const ▸ le_rfl) fun _ _ _ a => (h.alg_iff.1 a).1

end Subcurve

variable [Integers.Large L] (σ : PartialFieldEmb (constants L) Ω)

end Maass.Legs.ReciprocityClassField.Fibres
