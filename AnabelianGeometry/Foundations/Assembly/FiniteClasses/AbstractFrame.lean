import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Combinatorics.BackAndForth.FiniteOrCofiniteBound

namespace PadicSections
namespace G
namespace FrameLevelRelation

open GradedDefinability LabelledGroupData

structure Frame where
  O : Type
  sz : O → ℕ
  Ext : O → O → Prop
  Q : Type
  [grpQ : Group Q]
  dat : ℕ → O → Dat Q
  IsoL : (ℕ → O) → (ℕ → O) → Prop
  U : Ultrafilter ℕ
  m : ℕ

attribute [instance] Frame.grpQ

variable (F : Frame)

def rel (r j : ℕ) : F.O → F.O → Prop := Lev F.Ext (fun o o' => Same (F.dat j o) (F.dat j o')) r

structure Leaves : Prop where
  cof : (F.U : Filter ℕ) ≤ Filter.cofinite
  extSz : ∀ o x, F.Ext o x → F.sz x = F.sz o + 1
  same : ∀ j, Equivalence fun o o' => Same (F.dat j o) (F.dat j o')
  fin0 : ∀ j s, FinClOn (fun o => F.sz o = s) fun o o' => Same (F.dat j o) (F.dat j o')
  lim : ∀ r j n (s t : ℕ → F.O), (∀ i, F.sz (s i) = n) → (∀ i, F.sz (t i) = n) → F.IsoL s t →
    ∀ᶠ i in (F.U : Filter ℕ), rel F r j (s i) (t i)
  big : ∀ n, LargeExtensionBound.BigOn F.IsoL F.sz F.Ext n
  bf : ∀ n (s t : ℕ → F.O), (∀ i, F.sz (s i) = n) → (∀ i, F.sz (t i) = n) →
    (∀ i, rel F i (F.m + i) (s i) (t i)) → F.IsoL s t

end FrameLevelRelation
end G
end PadicSections
