import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction

noncomputable section

namespace PadicSections
namespace G
namespace TowerReductionStatements

open B

section Defs

variable {K L : Type} [Field K] [Field L] [Algebra (HE.Cl K) L]

def IsSeparatingTranscendental₂ (t : L) : Prop :=
  Transcendental (HE.Cl K) t ∧ Algebra.IsSeparable (IntermediateField.adjoin (HE.Cl K) {t}) L

def GaussL (u : ValuationSubring (HE.Cl K)) (t : L) (V : ValuationSubring L) : Prop :=
  (∀ c : HE.Cl K, algebraMap (HE.Cl K) L c ∈ V ↔ c ∈ u) ∧
  ∀ f : Polynomial (HE.Cl K), (∀ i, f.coeff i ∈ u) → (∃ i, u.valuation (f.coeff i) = 1) →
    V.valuation (f.eval₂ (algebraMap (HE.Cl K) L) t) = 1

variable {A : Type} [Field A] [Algebra L A]

def GaussT (l : ℕ) (S : Set (HPlace (HE.Cl K) L)) (u : ValuationSubring (HE.Cl K)) (t : L)
    (W : ValuationSubring (twT (HE.Cl K) L A l S)) : Prop :=
  GaussL u t (W.comap (algebraMap L (twT (HE.Cl K) L A l S)))

def IsGoodTowerReduction (p l g : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L)
    (W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)))
    {L' A' : Type} [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HR.kF (K := K) p) L')
    (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
    (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')) : Prop :=
  HR.IsHyperbolicCurveData (HR.kF (K := K) p) L' A' g S' ∧
  Function.Surjective r ∧ (∀ a : W, r a = 0 ↔ W.valuation (a : twT (HE.Cl K) L A l (Set.range S)) < 1) ∧
  (∀ (c : HR.kF (K := K) p) (h : algebraMap L _ (algebraMap (HE.Cl K) L c) ∈ W),
    r ⟨_, h⟩ = algebraMap L' _ (algebraMap _ L' c)) ∧
  (∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : L', r ⟨_, h⟩ = algebraMap L' _ y) ∧
  (∀ y : L', ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap L' _ y) ∧
  (∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : twT (HE.Cl K) L A l (Set.range S)),
    σ a ∈ W ↔ a ∈ W) ∧
  (∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)) ∧
  ∀ (i : Fin n) (Wp : towerPlace (HE.Cl K) L A l (Set.range S)), twOverSet (HE.Cl K) L {S i} _ Wp.1 →
    ∃ Wq : towerPlace (HR.kF (K := K) p) L' A' l (Set.range S'),
      twOverSet (HR.kF (K := K) p) L' {S' i} _ Wq.1 ∧
      (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

end Defs

end TowerReductionStatements
end G
end PadicSections
