import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.AvoidingFiniteSets
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.Statements
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.GeometricExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_rational_forall_theta_add_ne_zero (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (F : Finset T.M) :
    ∃ β, T.IsFixedOverSubfield (k0 K k Ω) β ∧ ∀ X ∈ F, T.ϑ (X + β) ≠ 0 := by
  obtain ⟨A, hA0, hA⟩ := hT.o11 F {1} (by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
  exact ⟨A, hA0, fun X hX => by simpa using hA X hX 1 (Finset.mem_singleton_self 1)⟩

end PadicSections.G.Mv
