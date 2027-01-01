import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LimitIsomorphism₂

open B FrattiniFrame UltralimitFunctionField

variable (F : Fam) (U : Ultrafilter ℕ) (ix : ℕ → F.I) {n0 : ℕ} (s : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n0)

abbrev kS : ℕ → Type := fun _ => F.k
abbrev FunctionFieldSequence : ℕ → Type := fun i => F.L (ix i)
abbrev ClosureSequence : ℕ → Type := fun i => F.A (ix i)
abbrev LabelSequence : Fin F.n → ∀ i, HPlace (kS F i) (FunctionFieldSequence F ix i) := fun c i => F.S (ix i) c
structure UltralimitData where
  Sf : Type
  [fSf : Field Sf]
  [aSf : Algebra (UP U (kS F)) Sf]
  iota : Sf →ₐ[UP U (kS F)] UP U (FunctionFieldSequence F ix)
  pl : (∀ i, HPlace (kS F i) (FunctionFieldSequence F ix i)) → HPlace (UP U (kS F)) Sf
  As : Type
  [fAs : Field As]
  [aAs : Algebra Sf As]
  J : As →+* UP U (ClosureSequence F ix)
  nuL : towerGaloisGroup₂ (UP U (kS F)) Sf As F.l (Sst (LabelSequence F ix) Sf pl) →* F.Q
  lay : FramedCurveLimitHypotheses (U := U) (g := (F.g : ℤ)) (p := F.p) (m := F.m) (b := F.b) (LabelSequence F ix)
    (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) Sf iota pl As
  lim : IsLimNu (m := F.m) (LabelSequence F ix) (fun i => F.nu (ix i)) Sf iota pl As J nuL

attribute [instance] UltralimitData.fSf UltralimitData.aSf UltralimitData.fAs UltralimitData.aAs


variable {F U}

variable (F U)

end LimitIsomorphism₂
end G
end PadicSections
