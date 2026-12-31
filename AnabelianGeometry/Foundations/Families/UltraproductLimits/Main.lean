import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayers

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness FrameLevelRelation GradedDefinability UltralimitFunctionField LimitIsomorphismProperties

def AllLimitLayers : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (ix : ℕ → F.I) (D : GeneralUltralimitData F U ix),
      LimitLayerDataAgreeGeneral (U := U) (g := (F.g : ℤ)) (p := F.p) (m := F.m) (b := F.b)
        (GeneralLabelSequence F ix) (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) D.Sf D.iota D.pl D.As

theorem same_refl {Q : Type} [Group Q] (D : Dat Q) : Same D D :=
  (SameDataEquivalence.same_equiv fun _ : Unit => D).refl ()

theorem same_symm {Q : Type} [Group Q] {D D' : Dat Q} (h : Same D D') : Same D' D :=
  (SameDataEquivalence.same_equiv fun b : Bool => cond b D D').symm (x := true) (y := false) h

theorem same_trans {Q : Type} [Group Q] {D D' D'' : Dat Q} (h : Same D D') (h' : Same D' D'') :
    Same D D'' :=
  (SameDataEquivalence.same_equiv fun o : Option Bool =>
    match o with
    | none => D
    | some true => D'
    | some false => D'').trans (x := none) (y := some true) (z := some false) h h'

theorem same_cast (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l m b j : ℕ) {n s s' : ℕ} {Q : Type} [Group Q] (S : Fin n → HPlace k L)
    (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k) (h : s = s') (P : Fin s → HPlace k L) :
    Same (dat k L A l m b j S nuS ze P) (dat k L A l m b j S nuS ze fun a => P (Fin.cast h.symm a)) := by
  subst h
  have hP : (fun a => P (Fin.cast rfl a)) = P := funext fun a => rfl
  rw [hP]
  exact same_refl _

end LimitLayers
end G
end PadicSections
