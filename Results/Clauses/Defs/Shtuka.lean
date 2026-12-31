import Mathlib

noncomputable section
namespace MainClauses.Defs
open Filter Topology MeasureTheory

structure TensorPowers where
  L : ℕ → Type
  [lattice : ∀ m, CompleteLattice (L m)]
  [modular : ∀ m, IsModularLattice (L m)]
  ext {m m'} : (Fin m ↪ Fin m') → CompleteLatticeHom (L m) (L m')
  ext_refl {m} (X : L m) : ext (Function.Embedding.refl _) X = X
  ext_trans {m m' m''} (e : Fin m ↪ Fin m') (e' : Fin m' ↪ Fin m'') (X : L m) : ext (e.trans e') X = ext e' (ext e X)
  T₁ : ℝ → L 1
  T₁_mono : Monotone T₁
  T₁_iSup : ⨆ w, T₁ w = ⊤
  rk : L 1 → ENNReal
  rk_mono : Monotone rk
  rk_modular (X Y) : rk (X ⊔ Y) + rk (X ⊓ Y) = rk X + rk Y
  rk_bot : rk ⊥ = 0
  rk_T₁ (w) : rk (T₁ w) = ENNReal.ofReal w

attribute [instance] TensorPowers.lattice TensorPowers.modular

end MainClauses.Defs
