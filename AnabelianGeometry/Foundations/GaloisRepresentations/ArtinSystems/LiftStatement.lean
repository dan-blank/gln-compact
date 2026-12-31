import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers

namespace PadicSections.G.GeometricGaloisSubgroup

open HE

def Lift (p : ℕ) {K L : Type} [Field K] [Field L] (j : Cl L → Cl K) (e : GK L) (g : GK K) :
    Prop :=
  ∀ x ∈ kSet (K := L) p, j (e x) = g (j x)

end PadicSections.G.GeometricGaloisSubgroup
