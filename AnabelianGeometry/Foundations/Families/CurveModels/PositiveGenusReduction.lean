import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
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

end FamTypes

end HR
end G
end PadicSections
