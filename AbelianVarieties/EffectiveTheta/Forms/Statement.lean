import AbelianVarieties.EffectiveTheta.Variety.PolarisationStatement

namespace ThetaBound

open AbelianVarietyPoints NumberField CategoryTheory

def Isomorphic {K : Fld} (A B : AbVar K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : Geo A →+ Geo B), ∀ P, (φ P).hom = P.hom ≫ f.hom

end ThetaBound
