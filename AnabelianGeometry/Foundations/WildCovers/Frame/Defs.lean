import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

namespace PadicSections
namespace Y

open PadicSections.B

structure WildCurveFrame (q : ℕ) [Fact q.Prime] where
  E : Type
  [fE : Field E]
  io : E →+* ℂ_[q]
  FZ : Type
  [fZ : Field FZ]
  [aZ : Algebra E FZ]
  Fb : Type
  [fFb : Field Fb]
  [aFb : Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
  G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb
  l : ℕ
  gX : ℕ
  h : ℕ
  ResidueIndexSet : Finset (ZMod l)
  ta : ConstantPreservingAut₃ E FZ
  ζl : E
  K' : Subfield E
  Γ : Type
  [gΓ : Group Γ]
  sE : Γ →* RingAut E
  act : Γ → ConstantPreservingAut₃ E FZ
  W0 : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb
  t0 : FZ
  ex0 : G.discRing2 W0 →+* PowerSeries ((PadicComplexInt q).comap io)
  xs : ℕ → HPlace E FZ
  tx : ℕ → E
  tt : ℂ_[q]
  zst : HPlace E FZ

attribute [instance] WildCurveFrame.fE WildCurveFrame.fZ WildCurveFrame.aZ WildCurveFrame.fFb WildCurveFrame.aFb WildCurveFrame.gΓ

structure KummerCoverAtZeroData {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) where
  FY : Type
  [fY : Field FY]
  [aEY : Algebra C.E FY]
  [aZY : Algebra C.FZ FY]
  [tY : IsScalarTower C.E C.FZ FY]
  m' : ℕ
  y : FY
  f : C.FZ
  δ : ConstantPreservingAut₃ C.E FY
  ζ : C.E
  W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb
  t : C.FZ
  ex : C.G.discRing2 W →+* PowerSeries ((PadicComplexInt q).comap C.io)
  z' : HPlace C.E C.FZ
  f0 : C.E
  c : C.E

attribute [instance] KummerCoverAtZeroData.fY KummerCoverAtZeroData.aEY KummerCoverAtZeroData.aZY KummerCoverAtZeroData.tY

end Y
end PadicSections
