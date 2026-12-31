import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.Statement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.QuarticTwistFamilies
import AutomorphicForms.GeneralLinear.BridgeTransfers.Equivalence

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

instance fnC : Fn ℂ := ⟨Complex.I, (·⁻¹), Complex.exp, Complex.log, fun z => z.re, fun z => z.im, fun z => ‖z‖⟩
section
variable {C : Type} [CommRing C] [TopologicalSpace C] [Fn C] (Ψ : C ≃+* ℂ)
structure Dic : Prop where
  iso : Iso Ψ
  i : Ψ Fn.i = Complex.I
  inv : ∀ x, Ψ (Fn.inv x) = (Ψ x)⁻¹
  re : ∀ x, Ψ (Fn.re x) = (Ψ x).re
  im : ∀ x, Ψ (Fn.im x) = (Ψ x).im
  nrm : ∀ x, Ψ (Fn.nrm x) = ‖Ψ x‖
  cj : ∀ x, Ψ (cj x) = starRingEnd ℂ (Ψ x)
  pw : ∀ t s (r : ℝ), 0 < r → Ψ t = r → Ψ (pw t s) = (r : ℂ) ^ Ψ s
  pos : ∀ x, Pos x ↔ ∃ r : ℝ, 0 < r ∧ Ψ x = r
  le : ∀ x y (a b : ℝ), Ψ x = a → Ψ y = b → (le x y ↔ a ≤ b)
  lt : ∀ x y (a b : ℝ), Ψ x = a → Ψ y = b → (lt x y ↔ a < b)
  ent : ∀ (f : C → C) (g : ℂ → ℂ), (∀ x, Ψ (f x) = g (Ψ x)) → (Entire f ↔ Differentiable ℂ g)
variable {E P : Type} [Field E] [NumberField E] (π : P ≃ Pl E)
theorem ae_iff {p : P → Prop} {p' : Pl E → Prop} (h : ∀ v, p v ↔ p' (π v)) : ForAllButFinitelyMany p ↔ ∀ᶠ w in cofinite, p' w := by
  constructor
  · rintro ⟨l, s, hs⟩
    refine mem_of_superset (Set.finite_range fun i => π (s i)).compl_mem_cofinite fun w hw => ?_
    obtain ⟨v, rfl⟩ := π.surjective w
    exact (h v).1 (hs v fun i e => hw ⟨i, e ▸ rfl⟩)
  · intro H
    obtain ⟨l, s, -, hs⟩ := (eventually_cofinite.1 H).fin_param
    refine ⟨l, fun i => π.symm (s i), fun v hv => (h v).2 (by_contra fun n => ?_)⟩
    obtain ⟨i, e⟩ := hs.superset n
    exact hv i (by simp [e])
end
theorem prime_iff {p : ℕ} : Prime p ↔ p.Prime := by
  rw [Nat.Prime, irreducible_iff]
  simp only [Nat.isUnit_iff]
  refine ⟨fun h => ⟨by have := h.1; omega, fun a b e => h.2 a b e.symm⟩, fun h => ⟨?_, fun a b e => h.2 e.symm⟩⟩
  obtain _ | _ | _ := p
  · simpa using @h.2 0 0 rfl
  · exact (h.1 rfl).elim
  · omega

def St_fn : Prop := IsFn ![1, Complex.I] ∧ ∀ (C : Type) [CommRing C] [TopologicalSpace C] [Fn C] (c : Fin 2 → C), IsFn c → ∃ Ψ : C ≃+* ℂ, Dic Ψ
end GeneralLinearForms.QuarticTwistFamilies
