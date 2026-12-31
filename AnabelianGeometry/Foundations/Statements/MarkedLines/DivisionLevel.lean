import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.FundamentalGroups.TowerActions.ContinuousActionStatements
import AnabelianGeometry.Foundations.Statements.OrbifoldLevels.InductiveStep
import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

namespace PadicSections
namespace G
namespace Sa

open B HR AffineCurveCorrespondences PuncturedLineSections Classical

noncomputable section

structure AmbientTower₂ (K : Type) [Field K] where
  T : Type
  [f : Field T]
  c : HE.Cl K →+* T
  X : Cv K
  s : X.G →* RingAut T
  nn : ValuationSubring T
attribute [instance] AmbientTower₂.f
structure MarkedLine₂ {K : Type} [Field K] (A : AmbientTower₂ K) where
  n : ℕ
  a : Fin n → Option (HE.Cl K)
  o : Fin n → ℕ
  M : Subfield A.T
  y : M
  j : M →+* MarkedLineTower 2 a
section
variable {K : Type} [Field K] (p : ℕ) {A : AmbientTower₂ K} (L L' : MarkedLine₂ A)
def MarkedLine₂.B : Prop := 3 ≤ L.n ∧ PtNorm L.a ∧ (∀ i, ∃ e ≥ 1, L.o i = 2 ^ e) ∧ (2 : ℚ) < ∑ i, (1 - 1 / (L.o i : ℚ)) ∧ L.j L.y = tM 2 L.a ∧ (∀ x, ∃ h : A.c x ∈ L.M, L.j ⟨_, h⟩ = cM 2 L.a x) ∧
  (∀ z, z ∈ L.j.range ↔ ∀ σ ∈ OrbifoldRelations 2 L.a L.o, σ z = z) ∧ ∀ f : A.T, IsAlgebraic L.M f
def MarkedLine₂.G : Set A.X.G := {g | A.s g L.y = L.y ∧ ∀ x ∈ FiniteMarkedPoints L.a, g.1 x = x}
end
end

end Sa
end G
end PadicSections
