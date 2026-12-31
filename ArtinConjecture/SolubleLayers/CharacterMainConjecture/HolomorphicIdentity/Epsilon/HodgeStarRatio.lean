import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Algebra
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
open Function Finset
local postfix:max "!" => Nat.factorial

variable {R k Λ 𝔽 Y α β N κ ι : Type} [CommRing R] [Field k] [CommRing Λ] [Field 𝔽] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype N] [DecidableEq N] [Fintype ι]

def wd (e : α ⊕ β ≃ N) (E : α → N → R) (H : β → N → R) : R := (Matrix.of fun a b => Sum.elim E H a (e b)).det
def pl (E G : α → N → R) : R := (Matrix.of fun a b => E a ⬝ᵥ G b).det

structure Star (e : α ⊕ β ≃ N) (E : α → N → k) (V : β → N → k) (ρ : k) : Prop where
  ne : ρ ≠ 0
  left : ∀ H, wd e E H = ρ * pl V H
  right : ∀ G, wd e G V = ρ⁻¹ * pl E G
  exL : ∃ H, wd e E H ≠ 0
  exR : ∃ G, wd e G V ≠ 0

variable (φ : Y → Λ →+* k)

def Hartogs (tw : Λ →+* 𝔽) (d : κ → Λ) : Prop := ∀ (n : ℕ) r, (∀ c, tw.IsIntegralElem (tw (d c) ^ n * r)) → tw.IsIntegralElem r

noncomputable def evalAtVectors (f : Λ →+* R) (v : β → N → R) : MvPolynomial (Σ _ : β, N) Λ →+* R := MvPolynomial.eval₂Hom f fun j => v j.1 j.2
@[simp] theorem evl_apply_C (f : Λ →+* R) (v : β → N → R) (c) : evalAtVectors f v (.C c) = f c := by simp [evalAtVectors]
@[simp] theorem evl_apply_X (f : Λ →+* R) (v : β → N → R) (j) : evalAtVectors f v (.X j) = v j.1 j.2 := by simp [evalAtVectors]

structure Gen (E : Y → α → N → k) (V : Y → β → N → k) (d : κ → Λ) (tw : Λ →+* 𝔽) (x : β → N → 𝔽) : Prop where
  zero : ∀ y a b, V y b ⬝ᵥ E y a = 0
  up : ∀ Φ, (∀ y (v : β → N → k), (∀ a b, v b ⬝ᵥ E y a = 0) → evalAtVectors (φ y) v Φ = 0) → evalAtVectors tw x Φ = 0
  down : ∀ y Φ, evalAtVectors tw x Φ = 0 → evalAtVectors (φ y) (V y) Φ = 0
  cover : ∀ y, ∃ c, φ y (d c) ≠ 0
  hartogs : Hartogs tw d

def IsCombinationOffZero (d : Λ) (Z : Y → ι → k) (f : Y → k) : Prop := ∃ M : ι → Λ, ∀ y, φ y d ≠ 0 → f y = ∑ l, φ y (M l) * Z y l

variable {φ} {d : κ → Λ} {tw : Λ →+* 𝔽}

theorem IsCombinationOffZero.trans {T : Type} [Fintype T] {d} {Z : Y → ι → k} {f} (g : Y → T → k) (a : IsCombinationOffZero φ d g f) (b : ∀ s, IsCombinationOffZero φ d Z (g · s)) : IsCombinationOffZero φ d Z f := by
  choose F a using a
  choose M b using b
  refine ⟨fun l => ∑ s, F s * M s l, fun y n => ?_⟩
  dsimp only at b
  simp only [a y n, b _ y n, map_sum, map_mul, mul_sum, sum_mul, mul_assoc]; exact sum_comm

variable {b r : N → Λ} {E : Y → α → N → k} {V : Y → β → N → k} {γ ρ : Y → k} {e : Option α ⊕ Option β ≃ N} [CharZero k] {t w : κ → N → Λ} {n : ℕ} {C : k}
  (hd : ∀ y c, φ y (d c) = φ y (b ⬝ᵥ t c) * φ y (r ⬝ᵥ w c))
include hd

variable {x : Option β → N → 𝔽} (g : Gen φ (fun y => Option.elim' (φ y ∘ b) (E y)) (fun y => Option.elim' (φ y ∘ r) (V y)) d tw x)
  (st : ∀ y, Star e (Option.elim' (φ y ∘ b) (E y)) (Option.elim' (φ y ∘ r) (V y)) (ρ y))
include g st

end ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
