import GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Pairs
import GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.GenericPairs

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Blur.Contact (mirror)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸}
  {C R δ q a b N N' ε η : ℝ} {θ : Pos}

namespace Cycle
variable {p : Nat.Primes} {𝕜 : Residue (matrices L) p} (Y : Cycle n 𝕜 σ)

def point (x : σ → Qbar) : FarPoint n := ⟨Y.g, chart Y.dir x⟩

def model (v : Spot (matrices L) p) (x : σ → Qbar) : FarModel L n := modelAt L p v.level Y.scale (Y.point x)

def centre (x : σ → ZMod p) : Centre n 𝕜 where
  toFarPoint := Y.point fun j => (x j).val
  linear := ⟨Y.stable, add_mem (Y.mem _) (sum_mem fun _ _ => Submodule.smul_mem _ _ (Y.mem _))⟩
  integral := Y.integral
  int i := by simpa only [point, chart, Pi.add_apply, Finset.sum_apply] using! (Y.int _ i).add (.sum _ fun j _ => (isIntegral_natCast _).mul (Y.int _ i))
  red := chart Y.red x
  has i := by
    simp only [point, chart, Pi.add_apply, Finset.sum_apply]
    exact has_add (Y.has _ i) (has_sum fun j => has_mul (by simp [Residue.Has]) (Y.has _ i))
  scale := Y.scale
  pos := Y.pos

omit [DecidableEq σ] in
theorem exists_disc {v : Spot (matrices L) p} {ε : Root p} (deep : v.ε.depth ≤ Y.scale * ε.depth) (x) (Λ : Lifts p σ δ) (i u) :
    ∃ D : Disc (Y.centre x) v, D.point = Y.point (ε.point (Λ.lift x i) u) := by
  have int : IsIntegral ℤ ε.val := .of_pow ε.ne.bot_lt (ε.pow_eq ▸ isIntegral_natCast _)
  refine ⟨⟨ε, deep, ∑ j, (ε.val ^ (ε.order - 1) * Λ.h i j + u j) • Y.dir j, sum_mem fun _ _ => Submodule.smul_mem _ _ (Y.mem _), fun k => ?_⟩, congrArg (FarPoint.mk Y.g) ?_⟩
  · rw [Finset.sum_apply]; exact .sum _ fun j _ => (((int.pow _).mul (isIntegral_intCast _)).add (isIntegral_intCast _)).mul (Y.int ..)
  simp only [centre, point, chart, add_assoc, smul_sum, ← sum_add_distrib, smul_smul, ← add_smul, mul_add, ← mul_assoc, mul_pow_sub_one ε.ne, ε.pow_eq]
  simp [Root.point, Lifts.lift, add_assoc]

end Cycle

namespace Stage
variable (S : Stage (matrices L) n σ β γ C R) (v : Spot (matrices L) S.p)

theorem exists_root : ∃ ε : Root S.p, S.X ^ n * ε.depth ∈ Set.Icc v.ε.depth (2 * v.ε.depth) := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (one_le_pow₀ (n := n) S.one_le) one_lt_two
  obtain ⟨e, h⟩ := IsAlgClosed.exists_pow_nat_eq v.ε.val (Nat.two_pow_pos k)
  have z := v.ε.depth_pos
  refine ⟨⟨e, 2 ^ k * v.ε.order, by simp [v.ε.ne], by rw [pow_mul, h, v.ε.pow_eq]⟩, ?_⟩
  rw [show Root.depth ⟨e, _, _, _⟩ = v.ε.depth / 2 ^ k by simp [Root.depth, div_div, mul_comm]]
  constructor <;> field_simp <;> linarith [pow_succ (2 : ℝ) k]

def root : Root S.p := (S.exists_root v).choose

variable (Λ : Lifts S.p σ δ)

def left (j : S.grid.P) (i : Λ.H) : σ → Qbar := v.ε.point (Λ.lift (S.grid.dir j) i) (Λ.u i)

def right (j : S.grid.P) (k : σ → Fin S.B) (i : Λ.H) : σ → Qbar := (S.root v).point (Λ.lift (S.grid.slide j k) i) (Λ.u i)

end Stage

variable [NeZero n]

end FormsAsCovers.Blur.Gauss
