import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section FamTypes

open FrattiniFrame LabelledGroupData


variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def TypeFamilyOnPlaces (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ) : Fam where
  I := {s // s ∈ PL}
  k := kF (K := K) p
  L := fun s => C.L s.1
  A := fun s => C.A s.1
  p := p
  g := C.g
  l := l
  n := n
  m := m
  b := b
  Q := π.ker ⧸ frattiniSeries₂ π.ker l m
  S := fun s => C.S s.1
  nu := fun s => (QuotientGroup.mk' (frattiniSeries₂ π.ker l m)).comp (C.al s.1).toMulEquiv.toMonoidHom
  ze := fun s => ze b s.1

variable {C : CurveFamilyAnyGenus p l n K π} {PL : Set (ValuationSubring (HE.Cl K))}
  {Gla : ℕ → ℕ → Subgroup (HE.GK K)} {ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p}

def distinctPlacesPointToTypeObject {m b r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) (h : Function.Injective x.2.2) (m' b' : ℕ) :
    MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m' b') where
  i := ⟨x.1.s, x.1.hs⟩
  s := r
  P := fun j => ⟨(x.2.2 j).1, (x.2.2 j).2.2.1, (x.2.2 j).2.1⟩
  inj := fun _a _a' haa => h (Subtype.ext (congrArg (fun V : HPlace (kF (K := K) p) (C.L x.1.s) => V.1) haa))
  off := fun a c hac => (x.2.2 a).2.2.2 c (congrArg Subtype.val hac)

variable (C PL Gla ze) in
def smG (m b j r : ℕ) (x y : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) : Prop :=
  ∃ (hx : Function.Injective x.2.2) (hy : Function.Injective y.2.2),
    Same (objectDatum _ j (distinctPlacesPointToTypeObject (ze := ze) x hx m b)) (objectDatum _ j (distinctPlacesPointToTypeObject (ze := ze) y hy m b))

def placeAsSizeZeroObject (m b : ℕ) (s : {s // s ∈ PL}) : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b) :=
  ⟨s, 0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

end FamTypes

end HR
end G
end PadicSections
