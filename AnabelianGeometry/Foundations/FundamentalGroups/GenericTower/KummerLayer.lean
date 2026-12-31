import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

noncomputable section

namespace PadicSections
namespace G

open B

def twUSet (k F : Type) [Field k] [Field F] [Algebra k F] (S : Set (HPlace k F)) (n : ℕ) :
    Set Fˣ :=
  {f | ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧ ∀ V, V ∉ S → (n : ℤ) ∣ D V}

def layerPlaces₂ {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    letI := layerConstantAlgebra H
    Set (HPlace k (towerLayerField H)) :=
  letI := layerConstantAlgebra H
  {V | ∃ V₀ ∈ S, V.1.comap (algebraMap L (towerLayerField H)) = V₀.1}

def IsLayerKummerCharacter {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (z : ℕ → k) (c : ℕ) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H)
    (ch : H →* Multiplicative (ZMod (l ^ c))) : Prop :=
  ∀ (g : H) (y : twT k L A l S), y ^ (l ^ c) = (f : twT k L A l S) →
    (g : towerGaloisGroup₂ k L A l S) y =
      algebraMap L _ (algebraMap k L (z c)) ^ (Multiplicative.toAdd (ch g)).val * y

def LayerTowerEqTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerAmbientAlgebra H
      ∀ y : A, y ∈ twT k (towerLayerField H) A l (layerPlaces₂ H) ↔ y ∈ twT k L A l S

def CanonicalGeneratorConj : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ (W W' : towerPlace k L A l S) (g si : towerGaloisGroup₂ k L A l S), (∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) →
      twCan z W si → twCan z W' (g * si * g⁻¹)

end G
end PadicSections

end
