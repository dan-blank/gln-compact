import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F]

structure Frames (S : Finset (FinitePrime F)) (n : ℕ) (𝓛 : Type) where
  c : 𝓛 → Matrix (Fin n) (Fin n) F
  c' : 𝓛 → Matrix (Fin n) (Fin n) F
  X : 𝓛
  e₁ : 𝓞 F
  Cfr : ℝ
  inj : Function.Injective fun L => (c L, c' L)
  symm : ∀ L, (c L * (c' L)ᵀ).IsSymm
  rank : ∀ L, ∃ s, minor (c L) (c' L) s ≠ 0
  cX : c X = 0
  c'X : c' X = 1
  ne_X : ∀ L, L ≠ X → c L ≠ 0
  e₁_prime : PrimeTo S e₁
  int : ∀ L i j, (∃ a : 𝓞 F, (a : F) = e₁ * c L i j) ∧ ∃ a : 𝓞 F, (a : F) = e₁ * c' L i j
  red₁ : ∀ L (σ : RPl F) i j, |σ (c L i j)| ≤ Cfr * htH (c L) (c' L) ∧
    |σ (c' L i j)| ≤ Cfr * htH (c L) (c' L)
  red₂ : ∀ L (σ : RPl F), entrySupNorm (gram (c L) (c' L) 1 (fun _ => 1) σ)⁻¹ ≤ (Cfr * htH (c L) (c' L)) ^ 2

structure Params (F : Type) [Field F] [NumberField F] (n : ℕ) (P : Type) [TopologicalSpace P] where
  g : P → ArchimedeanComponent₃ F n
  u : P → ℝ
  g_cont : Continuous g
  g_unit : ∀ p σ, (g p σ).det ≠ 0
  u_cont : Continuous u
  u_pos : ∀ p, 0 < u p
def IsPrimeToExceptionalSet (S : Finset (FinitePrime F)) (T : ℕ) : Prop := PrimeTo S (T : 𝓞 F)

variable {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type} [TopologicalSpace P]

structure Series (F : Type) [Field F] (n : ℕ) (𝓛 P : Type) where
  reps : Set (Matrix (Fin n) (Fin n) F)
  w : 𝓛 → ℕ → Matrix (Fin n) (Fin n) F → P → ℂ
  W : 𝓛 → ℝ → Matrix (Fin n) (Fin n) F → ℂ
  Γ : ℝ → ℂ

end CellEstimates
