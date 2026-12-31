import AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂

structure MarkedExtension (K : Type) [Field K] (n : ℕ) where
  E : Type
  [g : Group E] [t : TopologicalSpace E] [tg : IsTopologicalGroup E] [cp : CompactSpace E] [h2 : T2Space E] [td : TotallyDisconnectedSpace E]
  π : E →* HE.GK K
  c : Fin n → π.ker
attribute [instance] MarkedExtension.g MarkedExtension.t MarkedExtension.tg MarkedExtension.cp MarkedExtension.h2 MarkedExtension.td
section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (X : MarkedExtension K n)
def Geo (g : HE.GK K) : Prop := ∀ z ∈ HE.kSet (K := K) p, g z = z
def IsCyclotomicOnKernelCharacters : Prop := ∀ (e : X.E) (j m : ℕ), (∀ ζ : HE.Cl K, ζ ^ l ^ j = 1 → X.π e ζ = ζ ^ m) → ∀ χ : X.π.ker →* Multiplicative (ZMod (l ^ j)),
  IsOpen (χ.ker : Set X.π.ker) → ∀ x : X.π.ker, χ (MulAut.conjNormal e x) = χ x ^ m
def H1 (F : HE.GK K) (Q : ℕ) : Prop := Continuous X.π ∧ Function.Surjective X.π ∧ GenusZeroNumberField.Keeps X.π X.c ∧ IsCyclotomicOnKernelCharacters l X ∧
  (∀ e : X.E, Geo p (X.π e) → ∀ i, ∃ f ∈ X.π.ker, e * (X.c i : X.E) * e⁻¹ = f * (X.c i : X.E) * f⁻¹) ∧
  ∃ (C : MultiplicityOne₂.Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : X.E), X.π e = F ∧ IsGenus C.k C.L 0 ∧
    MultiplicityOne₂.FrobeniusMarkingWitness X.π X.c C (Set.range lab) lab Q al ph e
def Fil {m : ℕ} (X' : MarkedExtension K m) (σ : Fin m → Fin n) (i₀ : Fin n) (q : X.E →* X'.E) (s : HE.GK K →* X'.E) : Prop := Continuous q ∧
  Function.Surjective q ∧ X'.π.comp q = X.π ∧ (∀ i, (X'.c i : X'.E) = q (X.c (σ i))) ∧
  q.ker = (Subgroup.normalClosure {x | ∃ i ∉ Set.range σ, x = (X.c i : X.E)}).topologicalClosure ∧ Continuous s ∧
  ∀ e : X.E, (∀ x, x ∈ GenusZeroNumberField.KernelMarkedClosure X.π.ker X.c i₀ ↔ MulAut.conjNormal e x ∈ GenusZeroNumberField.KernelMarkedClosure X.π.ker X.c i₀) → s (X.π e) = q e
end
end PuncturedLineSections
end G
end PadicSections
