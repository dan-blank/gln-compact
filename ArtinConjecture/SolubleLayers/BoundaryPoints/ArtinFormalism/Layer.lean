import ArtinConjecture.SolubleLayers.BoundaryPoints.ArtinFormalism.NormRelations
import ArtinConjecture.SolubleLayers.BoundaryPoints.Boundary
import ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
import ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.RegularElements
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
noncomputable section
namespace ArtinSoluble.D.Artin
open Lines
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q z : Marked p}
  {A R : Type} [CommRing A] [Algebra (Qp p) A] [CommRing R] {𝒯 : Torus Y L}

def AtAux (θ : Sys L.K A) (j : R →+* A) (P : L.G → Prop) : Prop :=
  ∀ w ∉ D.R, D.Good w → w.IsDeep L.K → P (frob L.K w) → (θ.H w).eval 1 ∈ (IsUnit.submonoid R).map j

variable {f : Y.𝕋 →+* A} {hf : Y.Extends f} {j : R →+* A} {P : L.G → Prop}

variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C}

end ArtinSoluble.D.Artin
