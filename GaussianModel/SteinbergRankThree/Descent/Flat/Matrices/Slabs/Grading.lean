import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions

noncomputable section

namespace SteinbergRankThree.Descent.Matrices.Slabs

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {K F : Lin} [Tensor K] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {n : ℕ} {P : Set Site} {X Y : F.Sub ι}

theorem rk_sup_inf {B R : F.Sub ι} (d : B ⊓ R = ⊥) (X) : rk ((X ⊔ R) ⊓ B) = rk (X ⊓ (B ⊔ R)) - rk (X ⊓ R) := by
  have := rk_sup_add_inf (X ⊔ R) B
  rw [sup_right_comm, sup_assoc] at this
  linarith [rk_sup_add_inf X R, rk_sup_add_inf B R, rk_sup_add_inf X (B ⊔ R), rk_eq_zero.2 d]

structure Grading (F : Lin) (n : ℕ) where
  (R D : ℕ → F.Sub Unit)
  top : R 0 = ⊤
  bot : R n = ⊥
  sup (k : ℕ) : D k ⊔ R (k + 1) = R k
  inf (k : ℕ) : D k ⊓ R (k + 1) = ⊥

namespace Grading

variable (γ : Grading F n)

@[simps] def map (γ : Grading K n) (e : SitedFieldEmbedding K F) : Grading F n :=
  ⟨fun k => e (γ.R k), fun k => e (γ.D k), by simp [γ.top], by simp [γ.bot], fun k => by rw [← Hom.map_sup, γ.sup],
    fun k => by rw [← Hom.map_inf, γ.inf]; simp⟩

def In (C : Class F) : Prop := ∀ k, C (γ.R k) ∧ C (γ.D k)

theorem sum_sub (f : F.Sub Unit → ℝ) : ∑ k : Fin n, (f (γ.R k) - f (γ.R (k + 1))) = f ⊤ - f ⊥ := by
  rw [← γ.top, ← γ.bot, ← sum_range_sub' (f <| γ.R ·), sum_range]

@[simps] def partition : Partition F (Fin n) where
  event k := γ.D k
  sup_eq := top_unique <| γ.top ▸ Nat.decreasingInduction (motive := fun k _ => γ.R k ≤ _)
    (fun k l h => γ.sup k ▸ _root_.sup_le (le_sup_of_le (mem_univ ⟨k, l⟩) le_rfl) h) (by simp [γ.bot]) n.zero_le
  sum_rk := by
    have e (k : ℕ) : rk (γ.R k) - rk (γ.R (k + 1)) = rk (γ.D k) := by simpa [γ.sup] using (rk_sup_inf (γ.inf k) ⊤).symm
    simpa [e, rk_bot] using γ.sum_sub rk

variable {γ}

theorem In.map {γ : Grading K n} (h : γ.In (On P)) (e : SitedFieldEmbedding K F) : (γ.map e).In (On P) := fun k => ⟨e.on (h k).1, e.on (h k).2⟩

theorem In.mono {S} (h : γ.In (On P)) (l : P ⊆ S) : γ.In (On S) := fun k => ⟨On.mono (h k).1 l, On.mono (h k).2 l⟩

end Grading

end SteinbergRankThree.Descent.Matrices.Slabs
