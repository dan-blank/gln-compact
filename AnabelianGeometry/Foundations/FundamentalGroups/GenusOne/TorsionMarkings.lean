import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LevelSubgroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open B

section Lab

variable {F : Type} [Group F] [TopologicalSpace F] (l : ℕ) [Fact l.Prime]

def laM (la : F →* Multiplicative (Fin 2 → ℤ_[l])) (b : ℕ) : F →* Multiplicative (Fin 2 → ZMod (l ^ b)) :=
  (AddMonoidHom.toMultiplicative
    (AddMonoidHom.compLeft (PadicInt.toZModPow (p := l) b).toAddMonoidHom (Fin 2))).comp la

def IsAdicLabelling {n : ℕ} (c : Fin n → F) (la : F →* Multiplicative (Fin 2 → ℤ_[l])) : Prop :=
  Continuous la ∧ Function.Surjective la ∧ (∀ i, la (c i) = 1) ∧
    ∀ b : ℕ, (laM l la b).ker = LevelSubgroup₆ c (l ^ b)

end Lab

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

def HasTameValue {S : Set (HPlace k L)} (W : towerPlace k L A l S) (ga : towerGaloisGroup₂ k L A l S) (ze : ℕ → k) : Prop :=
  twRoots k l ze ∧ twCan ze W ga

end Lay

end GenusOneLevelSubgroup
end G
end PadicSections
