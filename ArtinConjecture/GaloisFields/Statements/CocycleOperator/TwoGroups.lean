import ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.RelativeCocycleSlantOperator
variable {Γ Γ' V V' R M M' : Type} [Group Γ] [Group Γ'] [MulAction Γ V] [MulAction Γ' V'] [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
def homogeneousCoboundary {G A : Type} [AddCommGroup A] {n : ℕ} (F : (Fin (n + 1) → G) → A) : (Fin (n + 2) → G) → A :=
  fun g => ∑ k : Fin (n + 2), ((-1 : ℤ) ^ k.val) • F (g ∘ k.succAbove)
def paths (i j : ℕ) : Finset (Fin (i + j + 1) → Fin (i + 1) × Fin (j + 1)) :=
  Finset.univ.filter fun P => (P 0).1.val = 0 ∧ (P 0).2.val = 0 ∧ ∀ k : Fin (i + j),
    (P k.castSucc).1 ≤ (P k.succ).1 ∧ (P k.castSucc).2 ≤ (P k.succ).2 ∧
    (P k.succ).1.val + (P k.succ).2.val = (P k.castSucc).1.val + (P k.castSucc).2.val + 1
def first {i j : ℕ} (P : Fin (i + j + 1) → Fin (i + 1) × Fin (j + 1)) (k : Fin (i + j)) : Prop :=
  (P k.castSucc).1 ≠ (P k.succ).1
def sgn {i j : ℕ} (P : Fin (i + j + 1) → Fin (i + 1) × Fin (j + 1)) : ℤ :=
  (-1) ^ (Finset.univ.filter fun kl : Fin (i + j) × Fin (i + j) => kl.1 < kl.2 ∧ ¬ first P kl.1 ∧ first P kl.2).card
structure Dat (Γ Γ' V V' R M M' : Type) [Group Γ] [Group Γ'] [MulAction Γ V] [MulAction Γ' V'] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] where
  ρ : Representation R Γ M
  ρ' : Representation R Γ' M'
  d : ℕ
  Bd : Finset V' → Prop
  Bd_sub : ∀ s t, s ⊆ t → Bd t → Bd s
  Bd_smul : ∀ (γ : Γ') s, Bd s → Bd (s.image (γ • ·))
  β : List (V × V') → (M' →ₗ[R] M)
  equiv : ∀ (γ : Γ) (γ' : Γ') s, β (s.map fun x => (γ • x.1, γ' • x.2)) = ρ γ ∘ₗ β s ∘ₗ ρ' γ'⁻¹
  cocycle : ∀ s : List (V × V'), s.length = d + 1 → ArtinSoluble.Z.K.cob β s = 0
  rel : ∀ s : List (V × V'), Bd (s.map Prod.snd).toFinset → β s = 0
  c : (Fin d → V') →₀ ℤ
  cycle : 2 ≤ d → ∀ (e : d = d - 1 + 1) (f : (Fin (d - 1) → V') → ℤ), (∀ (γ : Γ') t, f (fun a => γ • t a) = f t) →
    (∀ t, Bd (Finset.univ.image t) → f t = 0) →
    ∑ σ ∈ c.support, c σ * ∑ k : Fin (d - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0
  r : V' → Γ'
  r_smul : ∀ (γ : Γ') v, r (γ • v) = γ * r v
  vb : V
variable (D : Dat Γ Γ' V V' R M M')
def Dat.Z (i : ℕ) (F : (Fin (i + 1) → Γ') → M') (g : Fin (i + 1) → Γ) : M :=
  if h : i + 1 ≤ D.d then ∑ σ ∈ D.c.support, D.c σ • ∑ P ∈ paths i (D.d - 1 - i), sgn P •
    D.β (List.ofFn fun k => (g (P k).1 • D.vb, σ ⟨i + (P k).2.val, by have := (P k).2.isLt; omega⟩))
      (F fun a => D.r (σ ⟨a.val, by have := a.isLt; omega⟩))
  else 0
end ArtinGalois.RelativeCocycleSlantOperator
