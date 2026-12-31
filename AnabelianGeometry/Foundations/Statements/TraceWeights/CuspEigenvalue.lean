import Mathlib
import AnabelianGeometry.Foundations.Statements.TraceWeights.Part01
import AnabelianGeometry.Foundations.Statements.TraceWeights.PointCoordinates
import AnabelianGeometry.Foundations.Curves.TowerPoints.Chains
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.LocallyCuspidal
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open Classical

def LegendreCurve {K : Type} [Field K] (l : K) : WeierstrassCurve.Affine K := ⟨0, -(1 + l), 0, l, 0⟩

def IsNormalizedTateBasis {K : Type} [Field K] (l : K) (P : ℕ → Fin 2 → (LegendreCurve l).Point) : Prop :=
  Tq P ∧ co (P 1 0) = some (0, 0) ∧ co (P 1 1) = some (1, 0)

def L0 : Prop := ∀ (K : Type) [Field K] (l : K) (P : ℕ → Fin 2 → (LegendreCurve l).Point), (2 : K) ≠ 0 → l ≠ 0 → l ≠ 1 →
  IsNormalizedTateBasis l P → ∀ (n : ℕ) (Q : (LegendreCurve l).Point), 2 ^ n • Q = 0 → ∃ a : Fin 2 → ℤ, Q = ∑ i, a i • P n i

def IsLegendreTateRepresentation (P : ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) (r : TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]) : Prop :=
  IsNormalizedTateBasis (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) P ∧ Continuous r ∧ ∀ e, M2 (r e) ∧ ActsByTwoAdicMatrix P ⇑e.1.2 (r e)

def L1 : Prop := ∃ (P : ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) (r : TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]), IsLegendreTateRepresentation P r

def ForallLegendreRepresentation (X : (ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) → (TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]) → Prop) : Prop :=
  ∀ (P : ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) (r : TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]), IsLegendreTateRepresentation P r → X P r

def EqUpToSign (A B : GL (Fin 2) ℤ_[2]) : Prop := A = B ∨ A = -B

def L2 : Prop := ForallLegendreRepresentation fun _ r => ∀ (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2)) (x : HE.Cl ℚ)
  (k : Type) [Field k] (ρ : u →+* k) (hx : x ∈ u), u.valuation (2 : HE.Cl ℚ) = 1 → LiesOverResiduePoint 2 u V x →
  (∀ c, ρ c = 0 ↔ u.valuation c.1 < 1) →
  ∃ P' : ℕ → Fin 2 → (LegendreCurve (ρ ⟨x, hx⟩)).Point, IsNormalizedTateBasis (ρ ⟨x, hx⟩) P' ∧ ∀ (e : TripodPairGroup ℚ 2) (φ : k → k), PreservesValuationSubring e V →
    (∀ c c' : u, Tpi ℚ 2 e c.1 = c'.1 → φ (ρ c) = ρ c') → ActsByTwoAdicMatrix P' φ (r e)

def IsOpenContinuousSection (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2) : Prop :=
  IsOpen (W : Set (HE.GK ℚ)) ∧ Continuous s ∧ ∀ g, Tpi ℚ 2 (s g) = g.1

def IsInertiaElementAt₂ (u : ValuationSubring (HE.Cl ℚ)) (e : TripodPairGroup ℚ 2) : Prop := IsOddPlace u ∧ HE.InertAt (Tpi ℚ 2 e) u

def L3 : Prop := ForallLegendreRepresentation fun _ r => (∀ e, IsCyclotomicDeterminant (Tpi ℚ 2 e) (r e)) ∧
  ∀ (p f : ℕ) (e : TripodPairGroup ℚ 2) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2)) (x : HE.Cl ℚ),
    p.Prime → 1 ≤ f → IsOddPlace u → HE.Fr p (Tpi ℚ 2 e) u f → LiesOverResiduePoint 2 u V x → PreservesValuationSubring e V →
      (r e).1.trace = ((aq (p ^ f) (resOr u x) : ℤ) : ℤ_[2])

def IsConjugateUpToSign (A B B' : GL (Fin 2) ℤ_[2]) : Prop := M2 A ∧ EqUpToSign B' (A * B * A⁻¹)

def G1 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2), IsOpenContinuousSection W s → ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)),
  IsInertiaElementAt₂ u (s g) → ∃ (i : Fin 3) (V : ValuationSubring (TM ℚ 2)), CuP 2 i V ∧ PreservesValuationSubring (s g) V

def MovesTwoPowerRoot (e : TripodPairGroup ℚ 2) (y : TM ℚ 2) : Prop := ∃ (n : ℕ) (z : TM ℚ 2), z ^ 2 ^ n = y ∧ e.1.2 z ≠ z

def G2 : Prop := ∀ (e : TripodPairGroup ℚ 2) (u : ValuationSubring (HE.Cl ℚ)) (i : Fin 3) (V : ValuationSubring (TM ℚ 2)),
  IsInertiaElementAt₂ u e → CuP 2 i V → PreservesValuationSubring e V →
    (¬ CentralizesProjectionKernel₂ e ↔ MovesTwoPowerRoot e (![(tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), 1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))] i)) ∧ ¬ MovesTwoPowerRoot e (![1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), 1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))⁻¹] i)

def G3 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (u : ValuationSubring (HE.Cl ℚ)) (x : HE.Cl ℚ),
  IsOpen (W : Set (HE.GK ℚ)) → IsOddPlace u → x ≠ 0 → u.valuation x ≠ 1 →
    ∃ g ∈ W, HE.InertAt g u ∧ ∃ (n : ℕ) (η : HE.Cl ℚ), η ^ 2 ^ n = x ∧ g η ≠ η ∧ g x = x

def L6 : Prop := ForallLegendreRepresentation fun _ r => ∀ (W : Subgroup (HE.GK ℚ)) (r₀ : W →* GL (Fin 2) ℤ_[2])
  (C : WeierstrassCurve.Affine (HE.Cl ℚ)) (P₀ : ℕ → Fin 2 → C.Point),
  IsOpen (W : Set (HE.GK ℚ)) → (∀ g, M2 (r₀ g)) →
  (C.Δ ≠ 0 ∧ (∀ g ∈ W, C.map (g : HE.Cl ℚ →+* HE.Cl ℚ) = C) ∧ Tq P₀ ∧ ∀ g : W, ActsByTwoAdicMatrix P₀ ⇑g.1 (r₀ g)) →
    ∃ (x : HE.Cl ℚ) (V : ValuationSubring (TM ℚ 2)) (s' : W →* TripodPairGroup ℚ 2) (A : GL (Fin 2) ℤ_[2]), IsOpenContinuousSection W s' ∧
      LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s' g) V ∧ IsConjugateUpToSign A (r₀ g) (r (s' g))

end TwoAdicTraceWeights
end G
end PadicSections
