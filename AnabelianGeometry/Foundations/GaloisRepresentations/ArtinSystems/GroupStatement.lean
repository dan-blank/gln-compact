import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.ComplexRepresentations

namespace PadicSections.G.ProfiniteSystemConjugacy

open PadicSections.G.RepresentationTraceConjugacy

variable {E G : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]

def subgroupOverOpenSubgroup (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (E' : Subgroup E) : Subgroup G :=
  (E'.map (QuotientGroup.mk' F)).comap d

open Classical in
noncomputable def trOn {H : Type} [Group H] (E' : Subgroup H) {n : ℕ}
    (r : E' →* GL (Fin n) ℂ) (e : H) : ℂ :=
  if h : e ∈ E' then tr r ⟨e, h⟩ else 0

def act (U : Subgroup E) [U.Normal] (e : E) (be : U →* ℂˣ) : U →* ℂˣ :=
  be.comp (MulAut.conjNormal (H := U) e⁻¹).toMonoidHom

structure Sys (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) (c : G → E) (F0 : Subgroup E) :
    Prop where
  over_d : ∀ g, (QuotientGroup.mk' F) (c g) = d g
  pw : ∀ (g : G) (a : ℕ), IsConjBySubgroup F (c (g ^ a)) ((c g) ^ a)
  eq : ∀ s g : G, IsConjBySubgroup F (c (s * g * s⁻¹)) (c s * c g * (c s)⁻¹)
  le : F0 ≤ F
  isOpen : IsOpen ((F0.subgroupOf F : Subgroup F) : Set F)
  normal : F0.Normal
  ch : ∀ E' : Subgroup E, IsOpen (E' : Set E) → F ≤ E' → ∀ V : OpenKernelComplexRep E',
    ∃ rh : OpenKernelComplexRep (subgroupOverOpenSubgroup F d E'),
      (∀ g : subgroupOverOpenSubgroup F d E', tr rh.r g = trOn E' V.r (c g)) ∧
      (NoInv V.r {x : E' | (x : E) ∈ F0} → NoInv rh.r {g : subgroupOverOpenSubgroup F d E' | d g = 1})

def Ext (F U : Subgroup E) (be : U →* ℂˣ) (y : E) : Prop :=
  ∃ O : Subgroup E, IsOpen (O : Set E) ∧ y ∈ O ∧ O ⊓ F = U ∧ ∃ ch : O →* ℂˣ,
    IsOpen (ch.ker : Set O) ∧ ∀ (u : O) (hu : (u : E) ∈ U), ch u = be ⟨u, hu⟩

def Gen [IsTopologicalGroup G] (F : Subgroup E) [F.Normal] (d : G →* E ⧸ F) : Prop :=
  ∃ g0 : G, (Subgroup.closure (insert g0 {g : G | d g = 1})).topologicalClosure = ⊤

end PadicSections.G.ProfiniteSystemConjugacy
