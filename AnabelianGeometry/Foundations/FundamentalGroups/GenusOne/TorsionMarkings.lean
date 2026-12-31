import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LevelSubgroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open B

def lb0 (M : ℕ) : Fin 2 → ZMod M := ![1, 0]
def lb1 (M : ℕ) : Fin 2 → ZMod M := ![0, 1]
def lb2 (M : ℕ) : Fin 2 → ZMod M := ![1, 1]

section Lay

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

abbrev kernelFixedField₂ {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) : Type :=
  IntermediateField.fixedField lam.ker

instance lyY_alg {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M)) :
    Algebra k (kernelFixedField₂ lam) :=
  ((algebraMap L (kernelFixedField₂ lam)).comp (algebraMap k L)).toAlgebra

def IsLayerPlaceUnder {S : Set (HPlace k L)} (lam : towerGaloisGroup₂ k L A l S →* Multiplicative (Fin 2 → ZMod M))
    (W : towerPlace k L A l S) (V : HPlace k (kernelFixedField₂ lam)) : Prop :=
  V.1 = W.1.comap (IntermediateField.val (IntermediateField.fixedField lam.ker)).toRingHom

end Lay

end GenusOneLevelSubgroup
end G
end PadicSections
