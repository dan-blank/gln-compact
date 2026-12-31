import Mathlib
import AnabelianGeometry.Foundations.WildCovers.Frame.Defs
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Statement
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.Statements

open Filter

noncomputable section

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

structure L0Data (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] where
  q : ℕ
  [hq : Fact q.Prime]
  C : WildCurveFrame q
  FXq : Type
  [fXq : Field FXq]
  [aXq : Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) FXq]
  [algebraReducedFields : Algebra FXq C.Fb]
  [isScalarTowerReducedFields : IsScalarTower (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) FXq C.Fb]
  cZq : CycCov (k := IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) (F := FXq) C.l C.Fb
  σq : ConstantPreservingAut₃ (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb
  ζq : IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)
  p : ℕ
  [hp : Fact p.Prime]
  jp : C.E →+* ℂ_[p]
  FZp : Type
  [fZp : Field FZp]
  [aZp : Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp]
  GZp : V.GoodRed C.E ((PadicComplexInt p).comap jp) C.FZ FZp
  ReducedPlace₂ : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp
  tp : C.FZ
  auxSequence : ℕ → C.E
  padicAuxElement : ℂ_[p]

attribute [instance] L0Data.hq L0Data.fXq L0Data.aXq L0Data.algebraReducedFields L0Data.isScalarTowerReducedFields L0Data.hp
  L0Data.fZp L0Data.aZp

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

end Y
end PadicSections

end
