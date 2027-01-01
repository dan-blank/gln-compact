import GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.CovarianceSemistability
import GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.HarderNarasimhanChains

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row Finset

section

variable {L L' : Type*} [Row L] [Row L'] {A X : L} {A' : L'}

theorem Map.len_eq (f : Map L L') (X Y) : len (f.map X ⊔ Y) + len (X ⊓ f.comap Y) = len X + len Y := by
  have a := f.le ⟨0, 0, 1, le_rfl, le_rfl⟩ X Y
  have b := f.le ⟨0, 0, -1, le_rfl, le_rfl⟩ X Y
  simp only [Weight.val] at a b; linarith

@[simps] def Weight.both (θ : Weight) (κ : ℝ) : Weight := ⟨θ.m, θ.s + 1, θ.l + κ, θ.m_nonneg, by linarith [θ.s_nonneg]⟩

@[simp] theorem Weight.val_both (θ : Weight) (κ : ℝ) (X : L) : (θ.both κ).val X = θ.val X + wide X - κ * len X := by
  simp only [val, both]; ring

@[simps] def Weight.second (κ : ℝ) : Weight := ⟨0, 1, κ, le_rfl, zero_le_one⟩

@[simp] theorem Weight.val_second (κ : ℝ) (X : L) : (second κ).val X = wide X - κ * len X := by simp [val]

end

variable {L L' : ℕ → Type*} [∀ n, Row (L n)] [∀ n, Row (L' n)]

variable (L) in
structure Ladder where
  x (n : ℕ) : Map (L n) (L (n + 1))
  (A Z : ∀ n, L n)
  le (n) : A n ≤ Z n
  base (n) : (x n).map (A n) ≤ A (n + 1)
  top (n) : (x n).map (Z n) ≤ Z (n + 1)

namespace Ladder

variable (V : Ladder L) (V' : Ladder L') (R : ℕ)

def kernel : ℝ := ∑ n ∈ range R, (len (V.Z n ⊓ (V.x n).comap (V.A (n + 1))) - len (V.A n))

def val (w : Weight) (n : ℕ) : ℝ := w.val (V.Z n) - w.val (V.A n)

structure Good (θ : Weight) (κ γ m : ℝ) : Prop where
  low : ∃ τ, R * τ ≤ γ * m ∧ ∀ n ≤ R, Low (θ.both (κ + γ)) (V.A n) (V.Z n) τ
  kernel : (|θ.l| + κ + 1) * V.kernel R ≤ γ * m
  size : len (V.Z R) - len (V.A R) ≤ m
  mean : V.val θ 0 ≤ V.val θ R + γ * m

variable {V V' R} {θ : Weight} {κ γ m C : ℝ} {S : ∀ n, L n → L' n}

end Ladder

end FormsAsCovers.Summit.Products
