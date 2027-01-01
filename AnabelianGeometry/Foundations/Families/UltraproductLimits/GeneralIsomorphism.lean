import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs

noncomputable section

namespace PadicSections
namespace G
namespace FamilyLimitIsomorphism

open B FrattiniFrame UltralimitFunctionField

variable (F : Fam) (U : Ultrafilter ℕ) (ix : ℕ → F.I) {n0 : ℕ} (s : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n0)

abbrev kS : ℕ → Type := fun _ => F.k
abbrev GeneralFunctionFieldSequence : ℕ → Type := fun i => F.L (ix i)
abbrev GeneralClosureSequence : ℕ → Type := fun i => F.A (ix i)
abbrev GeneralLabelSequence : Fin F.n → ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F ix i) := fun c i => F.S (ix i) c
structure GeneralUltralimitData where
  Sf : Type
  [fSf : Field Sf]
  [aSf : Algebra (UP U (kS F)) Sf]
  iota : Sf →ₐ[UP U (kS F)] UP U (GeneralFunctionFieldSequence F ix)
  pl : (∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F ix i)) → HPlace (UP U (kS F)) Sf
  As : Type
  [fAs : Field As]
  [aAs : Algebra Sf As]
  J : As →+* UP U (GeneralClosureSequence F ix)
  nuL : towerGaloisGroup₂ (UP U (kS F)) Sf As F.l (Sst (GeneralLabelSequence F ix) Sf pl) →* F.Q
  lay : FramedCurveLimitHypothesesGeneral (U := U) (g := (F.g : ℤ)) (p := F.p) (m := F.m) (b := F.b) (GeneralLabelSequence F ix)
    (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) Sf iota pl As
  lim : IsLimNu (m := F.m) (GeneralLabelSequence F ix) (fun i => F.nu (ix i)) Sf iota pl As J nuL

attribute [instance] GeneralUltralimitData.fSf GeneralUltralimitData.aSf GeneralUltralimitData.fAs GeneralUltralimitData.aAs


variable {F U}

variable (F U)

end FamilyLimitIsomorphism
end G
end PadicSections
