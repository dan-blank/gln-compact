import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def grdVal {k F : Type} [Field k] [Field F] [Algebra k F] (P : HPlace k F) (f : F) : k :=
  open Classical in
  if h : ∃ c : k, P.1.valuation (f - algebraMap k F c) < 1 then h.choose else 0

def grdEff {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (m : ℕ) : Set (HDiv k F) :=
  {E | (∀ P, 0 ≤ E P) ∧ (∀ P, E (HPlace.push s P) = E P) ∧ (∀ P, S P ≠ 0 → E P = 0) ∧
    E.deg = m}

def grdZeta {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (H : F) : PowerSeries k :=
  PowerSeries.mk fun m => ∑ᶠ (E : HDiv k F) (_ : E ∈ grdEff s S m),
    E.prod fun P n => grdVal P H ^ n.toNat

end G
end PadicSections
