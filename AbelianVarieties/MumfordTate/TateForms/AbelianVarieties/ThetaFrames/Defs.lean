import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g n : ℕ}

def top (O : Mat ℂ (g + g)) : Matrix (Fin g) (Fin (g + g)) ℂ := O.submatrix (Fin.castAdd g) id
def bot (O : Mat ℂ (g + g)) : Matrix (Fin g) (Fin (g + g)) ℂ := O.submatrix (Fin.natAdd g) id
def blk {S : Type} (A B C D : Mat S g) : Mat S (g + g) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D)
def Leg (O : Mat ℂ (g + g)) : Prop := Oᵀ * StandardAlternatingMatrix₂ ℂ g * O = (2 * Real.pi * I : ℂ) • StandardAlternatingMatrix₂ ℂ g
def Frame (Z : Mat ℂ g) (O : Mat ℂ (g + g)) : Prop := Leg O ∧ ∃ A : Mat ℂ g, top O = A * NormalizedPeriodMatrix Z
noncomputable def O₀ (Z : Mat ℂ g) : Mat ℂ (g + g) := blk Z 1 ((-(2 * Real.pi * I) : ℂ) • 1) 0
noncomputable def tx (O : Mat ℂ (g + g)) (x : Fin (g + g) → ℝ) (f : (Fin g → ℂ) → ℂ)
    (b : Fin g → ℂ) : ℂ :=
  exp (-((bot O *ᵥ rc x) ⬝ᵥ ((1 / 2 : ℂ) • top O *ᵥ rc x + b))) * f (top O *ᵥ rc x + b)
noncomputable def hth (Z : Mat ℂ g) (y : Fin (g + g) → ℝ) (v : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, exp (Real.pi * I * ((zc l + rc (fs y)) ⬝ᵥ Z *ᵥ (zc l + rc (fs y))
    + ((2 : ℂ) • zc l + rc (fs y)) ⬝ᵥ rc (sn y) + 2 * ((zc l + rc (fs y)) ⬝ᵥ v)))

noncomputable def ThetaFrameMatrixD (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Mat ℂ g :=
  of fun j i => (f none 0 * pd i (f (some j)) 0 - f (some j) 0 * pd i (f none) 0) / f none 0 ^ 2
noncomputable def ThetaFrameMatrixQ (f : (Fin g → ℂ) → ℂ) : Mat ℂ g :=
  of fun j i => (f 0 * pd j (pd i f) 0 - pd j f 0 * pd i f 0) / f 0 ^ 2
def Serve (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Prop :=
  (∀ j, Differentiable ℂ (f j)) ∧ f none 0 ≠ 0 ∧ (ThetaFrameMatrixD f).det ≠ 0

structure Facts2 (g : ℕ) : Prop extends Facts g where
  serve : ∀ Z : Mat ℂ g, Sieg Z → ∃ y : Option (Fin g) → CharacteristicVector₂ (g + g), Serve fun j => hth Z (ch (y j))
  span : ∀ (Z : Mat ℂ g) F (M : ℕ), Sieg Z → Even M → M ≠ 0 → IsSec Z F →
    (∀ l, tr (zr (M • l)) F = F) → ∃ (s : Finset (Fin (g + g) → ℤ)) (c : (Fin (g + g) → ℤ) → ℂ),
      F = ∑ m ∈ s, c m • tr (rr M m) (thetaConstantWithChar Z)

end MumfordTateTateForms.AH
