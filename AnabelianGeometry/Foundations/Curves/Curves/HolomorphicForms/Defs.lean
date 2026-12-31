import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.CanonicalCurveBranches
import AnabelianGeometry.Foundations.WildCovers.Frame.CurveData

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]

def IsSemilinearFormAction (s : ConstantPreservingAut₃ E FZ) (P : KaehlerDifferential E FZ →+ KaehlerDifferential E FZ) :
    Prop :=
  (∀ f : FZ, P (KaehlerDifferential.D E FZ f) = KaehlerDifferential.D E FZ (s.σ f)) ∧
    ∀ (f : FZ) (ω : KaehlerDifferential E FZ), P (f • ω) = s.σ f • P ω

def FormInIsotypicPart (ta : ConstantPreservingAut₃ E FZ) (l : ℕ) (JJ : Finset (ZMod l)) (ζ : E)
    (ω : KaehlerDifferential E FZ) : Prop :=
  ∃ c : ZMod l → KaehlerDifferential E FZ, ω = ∑ j ∈ JJ, c j ∧
    ∀ j ∈ JJ, ∀ P, IsSemilinearFormAction ta P → P (c j) = algebraMap E FZ (ζ ^ j.val) • c j

variable (io) in
structure FormsClassesData (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (h : ℕ) where
  et : Fin h → KaehlerDifferential E FZ
  r : ℕ
  ea : Fin h → Fin r → FZ
  eb : Fin h → Fin r → FZ
  Pe : Matrix (Fin h) (Fin h) ℂ_[q]
  tl : (Fin h → ℤ_[q]) → ℕ → HDiv E FZ

variable {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {h : ℕ}

def FormsClassesData.Basis (B : FormsClassesData io G h) (ta : ConstantPreservingAut₃ E FZ) (l : ℕ) (JJ : Finset (ZMod l)) (ζ : E) :
    Prop :=
  (∀ j, B.et j = ∑ k, B.ea j k • KaehlerDifferential.D E FZ (B.eb j k)) ∧
  (∀ j, G.IsIntForm (B.et j) ∧ PadicSections.O.FormIn (k := E) 0 (B.et j) ∧ FormInIsotypicPart ta l JJ ζ (B.et j)) ∧
  ∀ ω : KaehlerDifferential E FZ, G.IsIntForm ω → PadicSections.O.FormIn (k := E) 0 ω →
    FormInIsotypicPart ta l JJ ζ ω →
    ∃! c : Fin h → (PadicComplexInt q).comap io, ω = ∑ j, algebraMap E FZ (c j : E) • B.et j

end K
end PadicSections
