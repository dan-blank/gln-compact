import GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Chain
import GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.GeometricSequence

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E F N X Q M : D} {φ γ w q c ω m η a b A B : ℝ} {Z : ℕ → D} {p y z n : ℕ} {St : D → Prop} {g τ : D → ℝ}

variable (σ P) in
inductive Made (φ : ℝ) (X : D) : ℕ → D → Prop
  | base : Made φ X 0 X
  | zero : Made φ X 0 0
  | iso {k l A B} : Made φ X k A → (A ≅ B) → k ≤ l → Made φ X l B
  | sum {k A B} : Made φ X k A → Made φ X k B → Made φ X (k + 1) (A ⊞ B)
  | sub {k A E B} : Made φ X k E → IsExt A E B → σ.below φ A → σ.above (φ - π / 2) B → Made φ X (k + 1) A
  | quot {k A E B} : Made φ X k A → Made φ X k E → IsExt A E B → σ.below φ A → Made φ X (k + 1) B
  | hi {k E} (θ) : Made φ X k E → θ ≤ φ → Made φ X (k + 1) (σ.hi θ E)
  | up {k E} : Made φ X k E → σ.below φ E → Made φ X (k + 1) (P.tw 1 E)

theorem Made.mono (h : Made σ P φ X y E) (l : y ≤ z := by omega) : Made σ P φ X z E := h.iso (.refl _) l

theorem Made.tw (h : Made σ P φ X z E) (t : P.Gentle σ) (b : σ.below φ E) (y : ℕ) : Made σ P φ X (z + y) (P.tw y E) := by
  induction y with
  | zero => exact h.iso (P.zero E).symm le_rfl
  | succ y ih => exact (ih.up (t.below_tw y b)).iso (P.add rfl E) le_rfl

variable (σ) in
structure Good (φ : ℝ) (St : D → Prop) (g : D → ℝ) (ω : ℝ) (E : D) : Prop where
  mem : St E
  below : σ.below φ E
  gauge : g E ≤ ω
  low : low σ (φ - 2 * π / 3) E ≤ ω

variable (σ P) in
def OnFibres (τ : D → ℝ) (B : ℝ) : Prop := ∀ V ψ, ∃ᶠ j in atTop, |τ (σ.hi ψ (P.fib j V))| ≤ B * σ.mass (P.fib j V)

variable (σ P) in
structure Small (g : D → ℝ) (w q γ ω m : ℝ) (p n : ℕ) (N : D) : Prop where
  vert : P.vert σ N < γ
  gauge : g N ≤ ω
  mass : σ.mass N ≤ m
  le_ω : n * γ ≤ ω
  le_m : n * γ ≤ m
  narrow : w * m ≤ ω
  short : q ≤ w * p

theorem Small.pos (s : Small σ P g w q γ ω m p n N) : 0 < γ := ((P.isSemi σ).nonneg N).trans_lt s.vert

variable (G : IsGauge σ P g w q c) (s : Small σ P g w q γ ω m p n N) (st : Made σ P φ M 3 N)

namespace Chain
variable (h : Chain σ P φ N Q Z)

set_option quotPrecheck false
local notation "ρ" y:max => σ.proj φ (P.tw (y : ℕ) (Z y))
local notation "ι" y:max => σ.proj (φ - π / 2) (P.tw (y : ℕ) (Z y))
local notation "ρ'" y:max => P.slope (σ.proj φ) (Z y)
local notation "ι'" y:max => P.slope (σ.proj (φ - π / 2)) (Z y)

include h s G st

variable (add : TriAdditive τ) (fib : OnFibres σ P τ B) (a0 : 0 ≤ a) (B0 : 0 ≤ B)
  (next : ∀ {X Y C}, IsExt X Y C → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) X → Good σ φ (Made σ P φ M (2 * n + 7)) g (10 ^ 6 * (c ^ 3 * ω)) Y → |τ C| ≤ a * σ.mass C + b)
include add fib a0 B0 next

end Chain

end FormsAsCovers.Rate.Fast
