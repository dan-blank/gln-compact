import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

structure CurveModelData (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (Fk : Type) [Field Fk] [Algebra k Fk] where
  C : Cv k Ω
  j : Fk →+* C.F
  e : B.HPlace k Fk → C.CurvePlace₂

namespace CurveModelData

variable {k Ω Fk : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Algebra k Fk]

def ok (M : CurveModelData k Ω Fk) : Prop := B.IsFunField k Fk ∧ M.C.IsCurveModelWithThetaCharacteristic ∧ ZarhinThetaJacobians.CarriesFunctionFieldToCurve M.C (k0 k k Ω) M.C.g M.j M.e

def md (M : CurveModelData k Ω Fk) (D : B.HDiv k Fk) : M.C.Dv := Finsupp.mapDomain M.e D

end CurveModelData

namespace T2

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def IsOrdinaryCharacter (𝒯 : T2 K k) (p l : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] (χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ) : Prop :=
  ∀ (a : ℕ) (M : CurveModelData k Ω (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))) (Δ : CoordinateDerivation₂ M.C) (D : B.HDiv k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))),
    ¬ l ∣ a → M.ok → IsKummerClass₂ l 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) (χ ^ a) (QuotientAddGroup.mk D) →
    Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F)

end T2

end PadicSections.G.Mv
