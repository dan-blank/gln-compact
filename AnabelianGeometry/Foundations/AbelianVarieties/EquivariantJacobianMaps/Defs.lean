import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Assembly

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Q

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def IsEquivariantCurveToJacobianMap (C C' : Cv k Ω) (T : ThetaVarietyData k Ω) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) {G G' : Type} [Group G]
    [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G')
    (ε : G → ℤ) (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  Mor k C' T π ∧ π C'.inf = 0 ∧ (∃ V V' : C'.CurvePlace₂, π V ≠ π V') ∧
  (∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
    (i X₁ : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv) →
    π (B.HPlace.push (ka (ρ' (φ g))) V) - π (B.HPlace.push (ka (ρ' (φ g))) V') = ZarhinThetaJacobians.cl T X₁) ∧
  ∀ (V V' : C'.CurvePlace₂) (X : T.M) (Xs : G → T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
    (∀ g, (i (Xs g) : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv)) →
    ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g) = Fintype.card G • ZarhinThetaJacobians.cl T X

end Q

end PadicSections.G.Mv
