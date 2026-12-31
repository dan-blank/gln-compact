import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinateStatement

noncomputable section

namespace PadicSections
namespace G

def HasPositiveFrobeniusDegree (p : ℕ) [Fact p.Prime] (h : HE.GK (RatFunc (ZMod p)))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) : Prop :=
  (∀ x, h x ∈ W ↔ x ∈ W) ∧ ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧
    ∀ x ∈ W, W.valuation ((h ^ d) x - x ^ (p ^ m)) < 1

def RepresentationPullback : Prop :=
  InertialPairOfNontrivialImage → InertiaImageInertialAtConjugate → AlgebraicClosureTransport →
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
  ∀ (H : Subgroup (HE.GK (RatFunc (ZMod p)))), IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : H →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ (g : H) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
      HE.InertAt (g : HE.GK (RatFunc (ZMod p))) W → V g = 1) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
  ∃ (ka Dd : Type) (_ : Field ka) (_ : Finite ka) (_ : CharP ka p) (_ : Field Dd) (_ : Algebra ka Dd),
    B.IsFunField ka Dd ∧ ∃ WW : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram WW ∧
    ∃ fp : ValuationSubring (HE.Cl K') → ValuationSubring Dd,
      (∀ v, {V : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) | ∃ s : ValuationSubring (HE.Cl K'),
        s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom = V ∧ fp s = v}.Finite) ∧
      ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
        r.Prime → r ≠ p → IsInertialPair p th r s W →
        fp s ≠ ⊤ ∧ (∃ w' : ValuationSubring (HE.Cl Dd), HE.below w' = fp s ∧ ∃ g, HE.FrobAt g w') ∧
        ∀ w' : ValuationSubring (HE.Cl Dd), HE.below w' = fp s → ∀ g, HE.FrobAt g w' →
          ∃ τ h : H, HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) ∧
            ∃ k k' : ℕ, 1 ≤ k ∧ 1 ≤ k' ∧ WW g ^ k = V h ^ k'

theorem below_top_eq_top {K : Type} [Field K] : HE.below (⊤ : ValuationSubring (HE.Cl K)) = ⊤ := by
  ext x; simp [HE.below, ValuationSubring.mem_comap]

end G
end PadicSections
