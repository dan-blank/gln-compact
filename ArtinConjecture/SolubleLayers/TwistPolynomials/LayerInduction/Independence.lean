import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.GaugeFixing
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.RankAlgebra
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F F' R R' P B Z Δ α β : Type} [Field F] [Field F'] [CommRing R] [CommRing R'] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {cB : B → B} {cZ : Z → Z} {r : ℕ}

variable {a : α → B} {b : β → B} {f : α ⊕ β → B}

theorem rank_add (M N : Matrix B B F) : (M + N).rank ≤ M.rank + N.rank := by
  rw [Matrix.rank, mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_smul (x : F) (M : Matrix B B F) : (x • M).rank ≤ M.rank := by simpa using rank_mul_le_right (x • 1 : Matrix B B F) M

def free (G : Pair (P ⊕ Z) R) : Pair P R := fun e => (G e).toBlocks₁₁

structure IndependenceSetting (c : B × Δ → B × Δ) (cB : B → B) (cZ : Z → Z) (r : ℕ) (g : Pair (B ⊕ Z) F) (G : Pair (B × Δ ⊕ Z) F) : Prop where
  cover : Cover c cB Prod.fst (Fintype.card Δ)
  even : Even r
  two : (2 : F) ≠ 0
  normal : ∀ e, Normal Prod.fst (Fintype.card Δ : F) (g e) (G e)
  above : ∀ e, Above (free g e) (free G e)
  pair : SkewPair cB r (free g)
  skew : ∀ e, IsSkew c (free G e)
  dom : (∀ M : Matrix B B F, IsSkew cB M → ∃ t : Z → F, (∀ z, t (cZ z) = -t z) ∧ ∀ e, (g e).toBlocks₁₂ * diagonal t * (g e).toBlocks₂₁ = M) ∧
    ∀ f : MvPolynomial (Bool × B × B) F, (∀ t : Z → F, (∀ z, t (cZ z) = -t z) → (∀ e, ev (pminor (g e)) (Sum.elim 0 t) ≠ 0) →
      f.eval (ents fun e => (matrixResolventSlope (g e) (Sum.elim 0 t)).toBlocks₁₁) = 0) → ∀ H : Pair B F, SkewPair cB r H → f.eval (ents H) = 0

end ArtinSoluble.G.LayerInduction
