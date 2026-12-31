import Mathlib
import AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

structure CoordinateDerivation₂ (C : Cv K Ω) where
  t₀ : C.F
  dr : Derivation Ω C.F C.F
  K₀ : C.Dv
  h₀ : t₀ ∈ C.F₀
  h₁ : dr t₀ = 1
  hK : ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ → V.1.valuation (dr τ) = V.1.valuation τ ^ (-K₀ V)

def un (C : Cv K Ω) (V : C.CurvePlace₂) : C.F := if h : ∃ τ : C.F, B.IsUnif V τ then Classical.choose h else 0

def RationallySpannedDivisors (C : Cv K Ω) (L : IntermediateField K Ω) : Set C.Dv :=
  {D | ∀ N : ℤ, C.IsSpannedOverSubfield L (B.LSp (D + C.nInf N))}

def IsCongruentModAdeles (C : Cv K Ω) (D : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) (f : C.F) : Prop :=
  ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ → V.1.valuation (ξ V - f) ≤ V.1.valuation τ ^ (-D V)

namespace CoordinateDerivation₂

variable {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

def FormsWithBoundedPoles (D : C.Dv) : Submodule Ω C.F := B.LSp (Δ.K₀ + D)

def CartierOperator (p : ℕ) (h : C.F) : C.F :=
  if hh : ∃ h' : C.F, h' ^ p = -((⇑Δ.dr)^[p - 1] h) then Classical.choose hh else 0

end CoordinateDerivation₂

def DerOn {R : Type} [Field R] (S : Subfield R) (δ : R → R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, δ a ∈ S ∧ δ (a + b) = δ a + δ b ∧ δ (a * b) = a * δ b + b * δ a

def IsDerivationLiftToFunctions (C : Cv K Ω) (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) : Prop :=
  DerOn (C.FunctionSubfieldOver L) δ ∧ ∀ a ∈ L, δ (algebraMap Ω C.F a) = algebraMap Ω C.F (D a)

namespace CoordinateDerivation₂

variable {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

def IsPolarPartOfDerivation (L : IntermediateField K Ω) (δ : C.F → C.F) (ξ : C.CurvePlace₂ →₀ C.F) : Prop :=
  ∀ (V : C.CurvePlace₂), ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f - ξ V * Δ.dr f ∈ V.1

end CoordinateDerivation₂

end PadicSections.G.Mv
