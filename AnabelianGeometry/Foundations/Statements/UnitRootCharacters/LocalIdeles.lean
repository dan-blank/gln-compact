import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.QuadraticMapFibres

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def idZ (Z : Finset (B.HPlace ka K)) (x : B.HPlace ka K → Kˣ) : Ide ka K := ⟨fun w => if w ∈ Z then x w else 1, Z.finite_toSet.subset fun w hw => by
  by_contra h
  simp only [Finset.mem_coe] at h
  exact hw (by simp [h])⟩
def unitIdeleRepresentative (Z : Finset (B.HPlace ka K)) (a : ℕ) (u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor (a • fD Z)).subgroupOf (UnitIdelesOneModDivisor 0)) : Ide ka K := idZ Z (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1.1
def RaySubgroupOfDivisor (f : B.HDiv ka K) : Subgroup (Ide ka K) := Subgroup.closure {h : Ide ka K | ∃ a : Kˣ, ∀ v, (h : B.HPlace ka K → Kˣ) v = a} ⊔ UnitIdelesOneModDivisor f
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
