import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.JointEndomorphismFamilies
import AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Defs
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G]

structure CornerMonoidData (X : Src K) (om : TeichmullerMapData X.k p) (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X))
    (Mv : Model W0 (p : W0) (SiV X)) (G PP : Type) [Group G] (j : Fin X.J) where
  Mo : Type
  [mo : Monoid Mo]
  HH : Type
  [gp : Group HH]
  [tp : TopologicalSpace HH]
  [tg : IsTopologicalGroup HH]
  [cp : CompactSpace HH]
  [td : TotallyDisconnectedSpace HH]
  ia : HH →* Mo
  r : ℕ
  s : ℕ
  Rt : Mo →* Matrix (Fin r) (Fin r) (WittRingOfSource X om)
  Ru : Mo →* Matrix (Fin s) (Fin s) (WittRingOfSource X om)
  chM : G → Mo →* (WittRingOfSource X om)ˣ
  laM : PP → Mo →* (WittRingOfSource X om)ˣ
  pi : HH →* Matrix.GeneralLinearGroup (Fin 2) W0
  io : Matrix (Fin r) (Fin s) (WittRingOfSource X om)
  ρ : Representation (WittRingOfSource X om) G (Fin r → WittRingOfSource X om)
  real : Mo → JointEndomorphismFamily X om Md Mu Mt Mv G PP
  e : JointEndomorphismFamily X om Md Mu Mt Mv G PP
  bt : ∀ κ, Module.Basis (Fin r) (Wkk X om κ) (LinearMap.range (e.Bt κ))
  bu : ∀ κ, Module.Basis (Fin s) (Wkk X om κ) (LinearMap.range (e.Bu κ))
  bv : ∀ κ, Module.Basis (Fin 2) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (e.TargetEndomorphism j κ))

attribute [instance] CornerMonoidData.mo CornerMonoidData.gp CornerMonoidData.tp CornerMonoidData.tg CornerMonoidData.cp CornerMonoidData.td

end

end Hzk
end G
end PadicSections
