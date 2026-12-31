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

def FrobeniusOnCanonicalGenerator : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S),
      (∀ y : L, ∃ y' : L, ph (algebraMap L _ y) = algebraMap L _ y') →
      (∀ y : L, ∃ y' : L, ph.symm (algebraMap L _ y) = algebraMap L _ y') →
      (∀ a : ℕ, ph (algebraMap L _ (algebraMap k L (z a))) =
        algebraMap L _ (algebraMap k L (z a)) ^ Q) →
      ∀ (W : towerPlace k L A l S), W.1.comap ph.toRingHom = W.1 →
      ∀ si g, twCan z W si → twIsConj ph si g → g = si ^ Q

def InertiaGroupsSeparated : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    (∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 → twStab W ≠ ⊥) ∧
    ∀ W W' : towerPlace k L A l S, twOverSet k L S _ W.1 → twOverSet k L S _ W'.1 → W ≠ W' →
      twStab W ⊓ twStab W' = ⊥

def CanonicalGeneratorConj : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ (W W' : towerPlace k L A l S) (g si : towerGaloisGroup₂ k L A l S), (∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) →
      twCan z W si → twCan z W' (g * si * g⁻¹)

end G
end PadicSections

end
