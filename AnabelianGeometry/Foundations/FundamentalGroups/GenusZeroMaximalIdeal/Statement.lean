import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

variable (K : Type) [Field K]

structure In where
  U : Type
  pl : U → ValuationSubring (Cl K)
  placeInjective₂ : Function.Injective pl
  act : GK K → U → U
  place_act : ∀ g u, pl (act g u) = HE.act g (pl u)
  act_one : ∀ u, act 1 u = u
  act_mul : ∀ g h u, act (g * h) u = act g (act h u)
  DF : ℕ → Subring (U → Cl K)

variable {K}

namespace In

variable (I : In K)

def AAu (P : I.U → Prop) : Prop :=
  ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u, below (I.pl u) ∉ S → P u

def HoldsOverFinitelyManyPlaces (P : I.U → Prop) : Prop :=
  ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u, P u → below (I.pl u) ∈ S

def O2 : Prop :=
  ∀ m, ∀ ta ∈ I.DF m, I.AAu (fun u => ta u = 0) ∨ I.HoldsOverFinitelyManyPlaces (fun u => ta u = 0)

def tr (g : GK K) (ta : I.U → Cl K) : I.U → Cl K := fun u => g (ta (I.act g⁻¹ u))

def O3 : Prop :=
  Monotone I.DF ∧ (∀ m, ∀ ta ∈ I.DF m, (fun u => (ta u)⁻¹) ∈ I.DF m) ∧
    ∀ m (g : GK K), ∀ ta ∈ I.DF m, I.tr g ta ∈ I.DF m

def UnionSubring : Subring (I.U → Cl K) := ⨆ m, I.DF m

def mm : Ideal I.UnionSubring where
  carrier := {ta | I.AAu (fun u => (ta : I.U → Cl K) u = 0)}
  add_mem' := by
    rintro a b ⟨S, hS, ha⟩ ⟨T, hT, hb⟩
    refine ⟨S ∪ T, hS.union hT, fun u hu => ?_⟩
    simp only [Set.mem_union, not_or] at hu
    simp [ha u hu.1, hb u hu.2]
  zero_mem' := ⟨∅, Set.finite_empty, fun u _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨S, hS, ha⟩
    exact ⟨S, hS, fun u hu => by simp [ha u hu]⟩

theorem mem_unionSubring (h3 : I.O3) {ta : I.U → Cl K} : ta ∈ I.UnionSubring ↔ ∃ m, ta ∈ I.DF m :=
  Subring.mem_iSup_of_directed h3.1.directed_le

abbrev UnionResidueField : Type := I.UnionSubring ⧸ I.mm

def residueFieldStructure (h : I.mm.IsMaximal) : Field I.UnionResidueField :=
  @Ideal.Quotient.field _ _ I.mm h

def IsFixingGaloisTower (l : ℕ) (Km : ℕ → IntermediateField K (Cl K)) : Prop :=
  Monotone Km ∧ (∀ m, FiniteDimensional K (Km m) ∧ IsGalois K (Km m)) ∧
    (∃ z ∈ Km 0, IsPrimitiveRoot z (if l = 2 then 4 else l)) ∧
    ∀ m, ∀ g ∈ (Km m).fixingSubgroup, ∀ ta ∈ I.DF m,
      I.tr (g : GK K) ta = ta

end In

end

end GenusZeroMaximalIdealLemmas
end G
end PadicSections
