import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G

def ActsOnConstantsWithDegree (p : ℕ) {E : Type} [Field E] (g : HE.GK E) (a : ProfiniteInteger) : Prop :=
  ∀ n : ℕ+, ∀ c ∈ HE.kSet (K := E) p, c ^ (p ^ (n : ℕ)) = c → g c = c ^ (p ^ (a.1 n).val)

structure IsGaloisHomToRatFuncDatum (p l : ℕ) [Fact p.Prime] (K' : Type) [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger) : Prop where
  cont : Continuous th
  ker : ∀ g, (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c) ↔
    (∀ c ∈ HE.kSet (K := K') p, g c = c)
  deg : ∀ g e, ActsOnConstantsWithDegree p (th g) e → ActsOnConstantsWithDegree p g (ProfiniteInteger.mul a e)
  degree_modEq : ∀ g e e', ActsOnConstantsWithDegree p (th g) e → ActsOnConstantsWithDegree p g e' → ∀ b : ℕ, 1 ≤ b → ∀ n : ℕ+,
    (n : ℕ) = orderOf (p : ZMod (l ^ b)) → e.1 n = e'.1 n
  hits : {v : ValuationSubring (RatFunc (ZMod p)) | ∃ (s : ValuationSubring (HE.Cl K'))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), s ≠ ⊤ ∧ HE.below W = v ∧
    ∃ ta, HE.InertAt ta s ∧ HE.IsProLElement l ta ∧ th ta ≠ 1 ∧ HE.InertAt (th ta) W}.Infinite

end G
end PadicSections
