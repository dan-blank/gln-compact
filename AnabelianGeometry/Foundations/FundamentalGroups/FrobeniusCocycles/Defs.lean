import Mathlib
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients
import AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.FunctionalEquation
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ FrattiniFrame Matrix Polynomial

variable {F : Type} [Group F] [TopologicalSpace F]
def Gd (l : ℕ) (φ : MulAut F) (Q : ℕ) : Prop :=
  ∃ (C : Cv l) (al : towerGaloisGroup₂ C.k C.L C.A l ∅ ≃ₜ* F) (ph : twT C.k C.L C.A l ∅ ≃+* twT C.k C.L C.A l ∅),
    twHypS (∅ : Set (HPlace C.k C.L)) ∧ twFrob Q ph ∧ ∀ s s', twIsConj ph s s' → al s' = φ (al s)
def TwistedContinuousCocycles₂ {l g : ℕ} [Fact l.Prime] (ab : F → T0 l g) (t : Tor l (T0 l g)) : Submodule (Kb l) (F → Kb l) where
  carrier := {z | Continuous z ∧ ∀ a b, z (a * b) = z a + t.1 (ab a) * z b}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨hu.add hv, fun a b => ?_⟩
    simp only [Pi.add_apply, hu' a b, hv' a b]
    ring
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    refine ⟨hu.const_smul c, fun a b => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hu' a b]
    ring
def IsCocycleDeterminant {l g : ℕ} [Fact l.Prime] (ab : F → T0 l g) (t : Tor l (T0 l g)) (β : MulAut F) (d : Kb l) : Prop :=
  ∃ T : TwistedContinuousCocycles₂ ab t →ₗ[Kb l] TwistedContinuousCocycles₂ ab t, (∀ z f, (T z).1 f = z.1 (β f)) ∧ LinearMap.det T = d
end Kal
end G
end PadicSections
