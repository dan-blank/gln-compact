import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.LFunctionRationality
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Residue

noncomputable section

namespace PadicSections
namespace G
namespace GeometricTowerFields

open B CurveTraceFormula EigenvalueRatioUnit

variable (p : ℕ) (K : Type) [Field K]

abbrev kk : Subfield (HE.Cl K) := Subfield.closure (HE.kSet (K := K) p)

abbrev LL : IntermediateField K (HE.Cl K) :=
  IntermediateField.adjoin K ((kk p K : Subfield (HE.Cl K)) : Set (HE.Cl K))

instance algebra_constants_constantExtension : Algebra (kk p K) (LL p K) :=
  (RingHom.codRestrict (kk p K).subtype (LL p K)
    (fun x => IntermediateField.subset_adjoin K _ x.2)).toAlgebra

def SL (S : Set (ValuationSubring K)) : Set (HPlace (kk p K) (LL p K)) :=
  {x | x.1.comap (algebraMap K (LL p K)) ∈ S}

def piK (x : HPlace (kk p K) (LL p K)) : ValuationSubring K := x.1.comap (algebraMap K (LL p K))

abbrev TT (l : ℕ) (S : Set (ValuationSubring K)) : IntermediateField (LL p K) (HE.Cl K) :=
  twT (kk p K) (LL p K) (HE.Cl K) l (SL p K S)

variable {p K}

def IsRestrictionToTower {l : ℕ} {S : Set (ValuationSubring K)} (σ : HE.GK K)
    (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) : Prop :=
  ∀ x : TT p K l S, ((g x : TT p K l S) : HE.Cl K) = σ (x : HE.Cl K)

def IsTowerRestriction {l : ℕ} {S : Set (ValuationSubring K)} (σ : HE.GK K) (ph : RingAut (TT p K l S)) : Prop :=
  ∀ x : TT p K l S, ((ph x : TT p K l S) : HE.Cl K) = σ (x : HE.Cl K)

def Cmp {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ} (M : Matrix (Fin n) (Fin n) E)
    (f : (Fin n → O) → (Fin n → O)) : Prop :=
  ∀ v, (fun i => ι (f v i)) = M.mulVec (fun i => ι (v i))

def TracesAtFixedPlaces : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E],
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (n : ℕ) (R : HE.GK K →* Matrix.GeneralLinearGroup (Fin n) E),
    (∀ i j, Continuous fun g => (R g : Matrix (Fin n) (Fin n) E) i j) →
    (∀ g i j, HR.IsIntegralOverPadicInt l ((R g : Matrix (Fin n) (Fin n) E) i j)) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((R g : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j)) →
  ∀ S : Set (ValuationSubring K), S.Finite → (⊤ : ValuationSubring K) ∉ S → 3 ≤ S.ncard →
    (∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ → HE.below s ∉ S → ∀ g, HE.InertAt g s → R g = 1) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
      [Module.Finite ℤ_[l] O] (ι : O →+* E), Function.Injective ι →
      (∀ x : E, HR.IsIntegralOverPadicInt l x → x ∈ Set.range ι) →
  ∀ (ph0 : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction ph0 ph → twFrob (Nat.card ka) ph →
  ∀ (ρ : Representation O (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (Fin n → O)) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O)),
      (∀ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), ∃ σ : HE.GK K, IsRestrictionToTower σ g) →
      (∀ σ : HE.GK K, (∀ x : TT p K l S, σ (x : HE.Cl K) = x) → R σ = 1) →
      (∀ (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ : HE.GK K), IsRestrictionToTower σ g → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g)) →
      Cmp ι (R ph0 : Matrix (Fin n) (Fin n) E) Φ →
    ∀ j : ℕ, 1 ≤ j → ∀ (W : towerPlace (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S))
      (x : HPlace (kk p K) (LL p K)),
      x ∉ SL p K S → phFix (ph ^ j) x → lies W x → keeps (ph ^ j) g W →
      ι (LinearMap.trace O _ (dualRep ρ g ∘ₗ ((Φ ^ j).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap)) =
        trF R (piK p K x) (j / placeDegreeLog (Nat.card ka) (piK p K x))

end GeometricTowerFields
end G
end PadicSections
