import Mathlib
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.Spaces

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical

def ForAllSpacePairs (P : ∀ (p : ℕ) (Α : AmbientData) (S T : Sp Α), Prop) : Prop := ∀ p : ℕ, p.Prime → ∀ Α : AmbientData, Α.IsValidAmbient → ∀ S T : Sp Α, S.IsValidSpace → T.IsValidSpace → P p Α S T
def G0 : Prop := ForAllSpacePairs fun p Α S _ => (∀ i (ξ : Α.St i), HasFinitePeriodicPoints (S.fr ξ) ∧ (∀ y, ∃ a, 1 ≤ a ∧ (S.fr ξ ^ a) y = y) ∧
    ∀ a, 1 ≤ a → S.fr (Α.pw ξ a) = S.fr ξ ^ a) ∧ ∀ Z, Inv S Z ∨ Ind S p Z → ∀ i (ξ : Α.St i) y, S.fr ξ y ∈ Z i ↔ y ∈ Z i
def G1 : Prop := ForAllSpacePairs fun _ Α S T => (∀ n, (Sp.pl Α n).IsValidSpace ∧ ∀ c, Hom (Sp.pl Α n) S fun _ _ => .inl c) ∧ (S.prod T).IsValidSpace ∧
  Hom S (S.prod T) (fun _ => Prod.fst) ∧ Hom T (S.prod T) (fun _ => Prod.snd) ∧ Hom S S (fun _ => id) ∧
  (∀ M, (S.pi M).IsValidSpace ∧ (∀ a, Hom S (S.pi M) fun _ y => y a) ∧ (S.sym M).IsValidSpace ∧
    (∀ π : Fin M → ∀ i, T.Y i → S.Y i, (∀ a, Hom S T (π a)) → Hom (S.pi M) T fun i t a => π a i t) ∧
    (∀ π, Hom S T π → Hom (S.sym M) (T.sym M) fun i => Sym.map (π i)) ∧
    ∀ e : ℕ, Inv (S.prod (S.sym M)) fun i => {q | (show Sym (S.Y i) M from q.2).1.count q.1 = e}) ∧
  Inv (S.prod S) (fun _ => {q | q.1 = q.2}) ∧ ∀ U : Sp Α, U.IsValidSpace → (∀ π ρ, Hom S U π → Hom T U ρ → Hom (S.prod T) U fun i u => (π i u, ρ i u)) ∧
    ∀ π ρ, Hom S T π → Hom T U ρ → Hom S U fun i u => π i (ρ i u)
def G2 : Prop := ForAllSpacePairs fun _ _ S T => (∀ c : ℤ, IsFibreCountDifference S fun _ _ _ _ => c) ∧ (∀ f f', IsFibreCountDifference S f → IsFibreCountDifference S f' → IsFibreCountDifference S (f - f') ∧ IsFibreCountDifference S (f * f')) ∧
  (∀ Z, Inv S Z → IsFibreCountDifference S fun i _ _ y => if y ∈ Z i then 1 else 0) ∧ ∀ π, Hom S T π → (∀ f, IsFibreCountDifference S f → IsFibreCountDifference T fun i ξ j t => f i ξ j (π i t)) ∧
    ∀ f, IsFibreCountDifference T f → IsFibreCountDifference S fun i ξ j y => ∑ᶠ t ∈ {t | (T.fr ξ ^ j) t = t ∧ π i t = y}, f i ξ j t
def G3 : Prop := ForAllSpacePairs fun _ _ S _ => ∀ f, IsFibreCountDifference S f → (∀ m, 1 ≤ m → IsFibreCountDifference S fun i ξ j y => f i ξ (j * m) y) ∧ ∃ h : ℕ → _, (∀ a, IsFibreCountDifference S (h a)) ∧
  ∀ i ξ j y, 1 ≤ j → (S.fr ξ ^ j) y = y → Rec (fun s => f i ξ (j * s) y) fun a => h a i ξ j y
end FixedPointSeriesCongruence
end G
end PadicSections
