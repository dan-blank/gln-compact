import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.RationalFamily

noncomputable section

namespace PadicSections
namespace G
namespace ProjectiveLineFamily

open B FrattiniFrame HR

variable {k' : Type} [Field k']

def placeOverPoint (x : Option k') (h : ∃ V : HPlace k' (RatFunc k'), OverPt x V) : HPlace k' (RatFunc k') :=
  h.choose

def castTowerGroup (l : ℕ) {S₀ S₁ : Set (HPlace k' (RatFunc k'))} (h : S₀ = S₁) :
    towerGaloisGroup₂ k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l S₀ →*
      towerGaloisGroup₂ k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l S₁ := by
  subst h; exact MonoidHom.id _

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def Mem (F : MarkedFamilyData p l n π) (u : ValuationSubring (HE.Cl K)) : Prop :=
  u ∈ F.Fm.PL ∧ ∀ c, ∃ V : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK u c) V

variable (F : MarkedFamilyData p l n π) (m b : ℕ)

def GenusZeroFamily : Fam where
  I := {u // Mem F u}
  k := kF (K := K) p
  L := fun _ => RatFunc (kF (K := K) p)
  A := fun _ => AlgebraicClosure (RatFunc (kF (K := K) p))
  p := p
  g := 0
  l := l
  n := n
  m := m
  b := b
  Q := π.ker ⧸ frattiniSeries₂ π.ker l m
  S := fun u c => placeOverPoint (F.aK u.1 c) (u.2.2 c)
  nu := fun u =>
    open Classical in
    if h : Set.range (fun c => placeOverPoint (F.aK u.1 c) (u.2.2 c)) = ptS (F.aK u.1) then
      (QuotientGroup.mk' (frattiniSeries₂ π.ker l m)).comp
        ((F.al u.1).toMulEquiv.toMonoidHom.comp (castTowerGroup l h))
    else 1
  ze := fun u =>
    open Classical in
    if h : F.Fm.ze b u.1 ∈ kF (K := K) p then ⟨_, h⟩ else 1

structure IsObjectPoint {r : ℕ} (x : PlaceDegreeTuple K r) : Prop where
  mem : Mem F x.1
  cst : ∀ j, x.2.2 j ∈ kF (K := K) p
  pl : ∀ j, ∃ V : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (some ⟨x.2.2 j, cst j⟩) V
  inj : Function.Injective fun j => placeOverPoint _ (pl j)
  off : ∀ j c, placeOverPoint _ (pl j) ≠ placeOverPoint (F.aK x.1 c) (mem.2 c)

def ob {r : ℕ} (x : PlaceDegreeTuple K r) (h : IsObjectPoint F x) : MarkedFamilyMember (GenusZeroFamily F m b) where
  i := ⟨x.1, h.mem⟩
  s := r
  P := fun j => placeOverPoint _ (h.pl j)
  inj := h.inj
  off := h.off

end ProjectiveLineFamily
end G
end PadicSections
