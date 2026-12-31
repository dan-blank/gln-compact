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
def Params.parameterSizeBound {n : ℕ} {P : Type} [TopologicalSpace P] (pa : Params F n P) (p : P) : ℝ :=
  gnorm (pa.g p) + pa.u p + (pa.u p)⁻¹

def IsPrimeToExceptionalSet (S : Finset (FinitePrime F)) (T : ℕ) : Prop := PrimeTo S (T : 𝓞 F)

variable {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type} [TopologicalSpace P]

structure Series (F : Type) [Field F] (n : ℕ) (𝓛 P : Type) where
  reps : Set (Matrix (Fin n) (Fin n) F)
  w : 𝓛 → ℕ → Matrix (Fin n) (Fin n) F → P → ℂ
  W : 𝓛 → ℝ → Matrix (Fin n) (Fin n) F → ℂ
  Γ : ℝ → ℂ

def Series.coef (se : Series F n 𝓛 P) (S : Finset (FinitePrime F)) (pa : Params F n P) (e ς : ℝ)
    (L : 𝓛) (T : ℕ) (y : Fin n → F) (p : P) : ℂ :=
  ∑' a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y},
    se.w L T a p * ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      Complex.exp ((e * ς + t * Complex.I) ^ 2) *
        ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) : ℝ) : ℂ) ^ (e * ς + t * Complex.I) * se.Γ t *
        ((finiteAbsOutside S a.1.det : ℝ) : ℂ) ^ (e * (e * ς + t * Complex.I) + 1 + n / 2) * se.W L t a)

structure Series.Bounds (se : Series F n 𝓛 P) (fr : Frames S n 𝓛) (pa : Params F n P)
    (b₁ κ' : ℝ) : Prop where
  reps_unit : ∀ a ∈ se.reps, a.det ≠ 0
  reps_ineq : ∀ a ∈ se.reps, ∀ a' ∈ se.reps, ∀ ν : Matrix (Fin n) (Fin n) F,
    ν.BlockTriangular id → (∀ i, ν i i = 1) → a' = ν * a → a' = a
  Γ_cont : Continuous se.Γ
  Γ_growth : ∃ (C : ℝ) (m : ℕ), ∀ t, ‖se.Γ t‖ ≤ C * (1 + |t|) ^ m
  W_cont : ∀ L a, Continuous fun t => se.W L t a
  W1_supp : ∃ Cv : FinitePrime F → ℝ, {v | Cv v ≠ 1}.Finite ∧ ∀ L t, ∀ a ∈ se.reps, se.W L t a ≠ 0 →
    ∀ v ∉ S, ∀ i j : Fin n, j.1 = i.1 + 1 → finiteTorusAbs v a i / finiteTorusAbs v a j ≤ Cv v
  W1_size : ∃ C : ℝ, ∀ L t, ∀ a ∈ se.reps, ‖se.W L t a‖ ≤
    C * (∏ᶠ (v : FinitePrime F) (_ : v ∉ S), ∏ i, max (finiteTorusAbs v a i) (finiteTorusAbs v a i)⁻¹) ^ b₁
  w_cont : ∀ L T a, Continuous (se.w L T a)
  W2_S : ∃ C : ℝ, ∀ L T p, ∀ a ∈ se.reps, IsPrimeToExceptionalSet S T → se.w L T a p ≠ 0 →
    ∀ v ∈ S, ∀ k < n, C⁻¹ ≤ wedgeF v a k ∧ wedgeF v a k ≤ C
  W2_inf : ∀ A' : ℝ, 0 ≤ A' → ∃ C : ℝ, ∀ L T p, ∀ a ∈ se.reps, IsPrimeToExceptionalSet S T →
    ‖se.w L T a p‖ ≤ C * ∏ σ : RPl F, ∏ i : Fin n,
      (realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i ^ (n - i.1) *
        min (realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i)
          (realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i)⁻¹ ^ κ' *
        if i.1 + 1 = n then (1 + realTorusAbs (fr.c L) (fr.c' L) T (pa.g p) σ a i) ^ (-A') else 1)

end CellEstimates
