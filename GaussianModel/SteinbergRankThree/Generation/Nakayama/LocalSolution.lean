import GaussianModel.SteinbergRankThree.Generation.Nakayama.Defs
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.Schwarz
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Global
open Half Function
open Filter hiding mul_mem_mul mem_sup
open Submodule (span mul_mem_mul mem_sup subset_span span_le)
open scoped NNReal MatrixGroups

variable [Datum] {𝕜 : Coef}

section
variable {U P Q : Type} [Leaf P] [Leaf Q] {π : U → U} {Y Y' : Set P} {ρ σ : U → P → ℝ≥0}

variable (𝕜 π Y ρ) in
def Fam : Submodule 𝕜.int (U × P → Cl) where
  carrier := {f | ∀ u, (fun y => f (u, y)) ∈ Sec 𝕜 Y (ρ u) ∧ ∀ y, f (π u, y) = f (u, y)}
  zero_mem' _ := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' a b u := ⟨add_mem (a u).1 (b u).1, by simp [(a u).2, (b u).2]⟩
  smul_mem' c f a u := ⟨Submodule.smul_mem _ c (a u).1, by simp [(a u).2]⟩

open scoped Classical in
variable (𝕜) in
@[simps] def single (v : U) : (P → Cl) →ₗ[𝕜.int] U × P → Cl where
  toFun f a := if a.1 = v then f a.2 else 0
  map_add' f g := by ext a; by_cases e : a.1 = v <;> simp [e]
  map_smul' c f := by ext; simp

end

variable {m R : ℕ} {t : Fin m → Plot} (p : Patch t)

def pair (i : Fin m) (y : Factor m → Hs) : Hs × Hs := (y (some (.inl i)), y (some (.inr i)))

@[fun_prop] theorem isFn_pair (i : Fin m) : IsFn 𝕜 (pair i) := by unfold pair; is_fn

end SteinbergRankThree.CoordinateGeneration.Global
