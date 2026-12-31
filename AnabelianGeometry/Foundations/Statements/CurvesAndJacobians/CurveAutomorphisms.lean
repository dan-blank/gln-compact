import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section R

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def ka {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) : B.ConstantPreservingAut₃ Ω C.F :=
  ⟨γ.toRingEquiv, fun c => ⟨c, γ.commutes c⟩, fun c => ⟨c, γ.symm.commutes c⟩⟩

variable (k) in
def RationalAutomorphisms (C : Cv K Ω) : Set (C.F ≃ₐ[Ω] C.F) :=
  {γ | ∀ f : C.F, f ∈ C.FunctionSubfieldOver (k0 K k Ω) ↔ γ f ∈ C.FunctionSubfieldOver (k0 K k Ω)}

def eX {C : Cv K Ω} {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ)
    (X : C.Dv) : C.Dv :=
  ∑ g : G, ε g • B.HDiv.push (ka (ρ g)) X

variable (k) in
def IsPointFieldDivisorDatum (C : Cv K Ω) {C' : Cv K Ω} (P : C'.CurvePlace₂) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (X : C.Dv) : Prop :=
  X ∈ B.DegreeZeroDivisors Ω C.F ∧ C.fl X ≤ C'.ptF (k0 K k Ω) P ∧ ¬ C.fl X ≤ k0 K k Ω ∧
    eX ρ ε X - Fintype.card G • X ∈ B.Prin Ω C.F

variable (k) in
def Cor (C : Cv K Ω) {C' : Cv K Ω} (P : C'.CurvePlace₂) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)) (ε : G → ℤ) (X : C.Dv) : Prop :=
  IsPointFieldDivisorDatum k C P ρ ε X ∧ ∀ (g : G) (σ : Ω ≃ₐ[K] Ω), (∀ c ∈ k0 K k Ω, σ c = c) →
    C'.gp σ P = B.HPlace.push (ka (ρ' g)) P →
    C.fl (C.gs σ X - B.HDiv.push (ka (ρ g)) X) ≤ k0 K k Ω

end R

end PadicSections.G.Mv
