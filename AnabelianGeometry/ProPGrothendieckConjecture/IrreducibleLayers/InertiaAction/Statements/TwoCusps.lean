import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F G : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G] (A : FilledCuspSurfaceGroup p g n P F) (x : Multiplicative ℤ_[p] →ₜ* P)
def TwoCuspSubgroup : Subgroup P := (Subgroup.closure {x (ofAdd 1), A.c 1}).topologicalClosure
def VanishesOnCuspTuples {j : ℕ} {R : Type} [Zero R] (φ : (Fin j → F) → R) : Prop := ∀ s : Fin j → Multiplicative ℤ_[p], φ (A.φ ∘ x ∘ s) = 0
abbrev cj (s : Multiplicative ℤ_[p]) {j : ℕ} (t : Fin j → F) : Fin j → F := MulAut.conj (A.φ (x s)) ∘ t
variable (σ : G →* MulAut P) (ac : G →* MulAut F) (χ : G →* ℤ_[p]ˣ) (C : Multiplicative ℤ_[p] →ₜ* G)
structure IsTwoCuspAction : Prop where
  ct : Continuous fun z : G × P => σ z.1 z.2
  ph : ∀ e q, A.φ (σ e q) = ac e (A.φ q)
  sx : ∀ e t, σ e (x (ofAdd t)) = x (ofAdd (χ e * t))
  sy : ∀ e, ∃ κ ∈ A.N, ∀ t, σ e (A.c t) = κ * A.c (χ e * t) * κ⁻¹
  cc : ∀ e t, e * C (ofAdd t) * e⁻¹ = C (ofAdd (χ e * t))
  ac1 : ∀ s, χ (C s) = 1 ∧ ac (C s) = MulAut.conj (A.φ (x s))
  inf : ∃ e, ¬ IsOfFinOrder (χ e)
  lf : ∀ e q t, t ≠ 1 → ac e t = q * t * q⁻¹ → IsOfFinOrder (χ e)
end
def ForallCuspSetting (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] (A : FilledCuspSurfaceGroup p g n P F), KernelMeasureFiltration A → (Multiplicative ℤ_[p] →ₜ* P) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (Λ : KernelMeasureFiltration A) (x : Multiplicative ℤ_[p] →ₜ* P), Λ.J1 → Λ.J2 →
    Function.Injective (A.φ ∘ x) → (∀ q s, s ≠ 1 → Commute q (A.φ (x s)) → ∃ t, q = A.φ (x t)) → T p g n P F A Λ x
def InvariantMeasuresOnCusp : Prop := ForallCuspSetting fun p _ _ _ _ F _ _ _ _ _ A _ x => ∀ j (m : TestFunctionFunctional p (Fin j → F)) k s, s ≠ 1 → IsPadicMeasure₂ m → (∀ φ ψ, IsScaledPullback 1 (cj A x s) φ ψ → m k φ = m k ψ) → ∀ φ : LocallyConstant _ _, VanishesOnCuspTuples A x φ → m k φ = 0
def SU : Prop := ForallCuspSetting fun _ _ _ _ _ _ _ _ _ _ _ A Λ x => ∀ j, ∀ f ∈ Λ.H (j + 1), (∀ k (φ : LocallyConstant _ _), VanishesOnCuspTuples A x φ → Λ.pr (j + 1) f k φ = 0) → ∃ t ∈ TwoCuspSubgroup A x, t⁻¹ * f ∈ Λ.H (j + 2)
end ProPGrothendieck.MarkedExtensions₂.T
