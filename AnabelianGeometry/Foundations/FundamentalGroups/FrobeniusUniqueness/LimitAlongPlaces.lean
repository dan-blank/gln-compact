import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ReductionAlongGoodPlaces

open B TowerReductionStatements

def RedAt (p l g : ℕ) {n : ℕ} {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
    [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L) (t : L) (u : ValuationSubring (HE.Cl K))
    (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    {L' A' : Type} [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')) : Prop :=
  GaussT l _ u t W ∧ IsGoodTowerReduction p l g S W S' r be

structure RedSeq (p l g : ℕ) {n : ℕ} {K : Type} [Field K] {L A : Type} [Field L] [Field A]
    [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L) (t : L) : Type 1 where
  u : ℕ → ValuationSubring (HE.Cl K)
  u_ne : ∀ i, u i ≠ ⊤
  dist : Pairwise fun i j => HE.below (u i) ≠ HE.below (u j)
  W : ∀ i, ValuationSubring (twT (HE.Cl K) L A l (Set.range S))
  L' : ℕ → Type
  A' : ℕ → Type
  [fL : ∀ i, Field (L' i)]
  [fA : ∀ i, Field (A' i)]
  [aL : ∀ i, Algebra (HR.kF (K := K) p) (L' i)]
  [aA : ∀ i, Algebra (L' i) (A' i)]
  S' : ∀ i, Fin n → HPlace (HR.kF (K := K) p) (L' i)
  r : ∀ i, W i →+* twT (HR.kF (K := K) p) (L' i) (A' i) l (Set.range (S' i))
  be : ∀ i, towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) (L' i) (A' i) l (Set.range (S' i))
  ok : ∀ i, RedAt p l g S t (u i) (W i) (S' i) (r i) (be i)

attribute [instance] RedSeq.fL RedSeq.fA RedSeq.aL RedSeq.aA

end ReductionAlongGoodPlaces
end G
end PadicSections
