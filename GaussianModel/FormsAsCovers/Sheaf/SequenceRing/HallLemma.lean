import GaussianModel.QuaternionForms.Length.Gauge

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open QuaternionForms Submodule Function
open scoped ENNReal

variable {A Λ Λ' M M' N Δ ι β : Type} [Ring A] [Ring Λ] [Ring Λ'] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  [AddCommGroup M'] [Module Λ' M'] [Module A M'] [SMulCommClass A Λ' M'] [AddCommGroup N] [Module Λ N] [Fintype ι]

variable (Λ M) in
abbrev act (a : A) : M →ₗ[Λ] M := DistribSMul.toLinearMap Λ M a

def row (p : ι → A) : (ι → M) →ₗ[Λ] M := ∑ j, act Λ M (p j) ∘ₗ .proj j

@[simp] theorem row_apply (p : ι → A) (ξ : ι → M) : row (Λ := Λ) p ξ = ∑ j, p j • ξ j := by simp [row]

def sols (Γ : Δ → Submodule Λ M) (D : ι → Δ) (g : β → ι → A) : Submodule Λ (ι → M) := .pi .univ (Γ ∘ D) ⊓ ⨅ k, (row (g k)).ker

@[simp] theorem mem_sols {Γ : Δ → Submodule Λ M} {D : ι → Δ} {g : β → ι → A} {ξ} :
    ξ ∈ sols Γ D g ↔ (∀ j, ξ j ∈ Γ (D j)) ∧ ∀ k, ∑ j, g k j • ξ j = 0 := by simp [sols]

structure SectionFormula (A Δ : Type) where
  ι : Type
  β : Type
  [fintype : Fintype ι]
  [finite : Finite β]
  D : ι → Δ
  g : β → ι → A
  p : ι → A

namespace SectionFormula

attribute [instance] fintype finite

variable (F F' : SectionFormula A Δ) (Γ : Δ → Submodule Λ M)

def eval : Submodule Λ M := (sols Γ F.D F.g).map (row F.p)

abbrev smul (a : A) : SectionFormula A Δ := { F with p := (a * F.p ·) }

theorem eval_smul (a : A) : (F.smul a).eval Γ = (F.eval Γ).map (act Λ M a) := by
  rw [eval, eval, ← map_comp]; congr 1; exact LinearMap.ext fun _ => by simp [mul_smul]

end SectionFormula

variable (A) in
def IsPair (Γ : Δ → Submodule Λ M) (Γ' : Δ → Submodule Λ' M') (Z : Submodule Λ M) (Z' : Submodule Λ' M') : Prop :=
  ∃ F : SectionFormula A Δ, F.eval Γ = Z ∧ F.eval Γ' = Z'

namespace IsPair

variable {Γ : Δ → Submodule Λ M} {Γ' : Δ → Submodule Λ' M'} {Y Z : Submodule Λ M} {Y' Z' : Submodule Λ' M'}

theorem map (a : A) : IsPair A Γ Γ' Y Y' → IsPair A Γ Γ' (Y.map (act Λ M a)) (Y'.map (act Λ' M' a)) := by
  rintro ⟨F, rfl, rfl⟩; exact ⟨F.smul a, F.eval_smul .., F.eval_smul ..⟩

end IsPair

theorem gauge_map_le (G : Gauge Λ) (f : M →ₗ[Λ] N) (X : Submodule Λ M) : G (X.map f) ⊥ ≤ G X ⊥ := by simpa using G.map_le f X ⊥

theorem gauge_map_eq (G : Gauge Λ) {f : M →ₗ[Λ] N} (i : Injective f) (X : Submodule Λ M) : G (X.map f) ⊥ = G X ⊥ := by simpa using G.map_eq i X ⊥

end FormsAsCovers.Sheaf.Ring
