import GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.Main
import GaussianModel.SteinbergRankThree.Descent.Walls.Product.Main
import GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {N A B : (Fun k).Sub Unit} {X Y : Sys (Fun k)} {μ ν Λ a σ ε : ℝ}

variable (S) in
abbrev height (A : (Fun k).Sub Unit) : ℝ := Surf.dot (1, 0) (S.chern A)

variable (S) in
structure Gentle (A : (Fun k).Sub Unit) (μ : ℝ) : Prop where
  subsheaf : S.V.Subsheaf A
  bound : S.SlopeBound (1, 0) A ⊤ μ

theorem Gentle.mono (h : Gentle S A μ) (l : μ ≤ ν) : Gentle S A ν :=
  ⟨h.1, fun _ y a t => (h.2 y a t).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono a)))⟩

theorem Gentle.of_perm {g} (h : Gentle S (perm g A) μ) : Gentle S A μ :=
  ⟨by simpa using h.1, fun Y y a _ => by simpa [Surf.chern, ← sys_perm g ⊤ A, ← sys_perm g ⊤ Y] using h.2 (Y := perm g Y) (by simpa) ((perm g).mono a) le_top⟩

@[simp] theorem gentle_perm (g) : Gentle S (perm g A) μ ↔ Gentle S A μ := ⟨.of_perm, fun h => .of_perm (g := g⁻¹) (by simpa)⟩

variable (S) in
def Sloped (X : Sys (Fun k)) (μ : ℝ) : Prop := S.V.const X.source ∧ Gentle S X.kernel μ

@[simp] theorem sloped_sys : Sloped S (sys N A) μ ↔ S.V.const N ∧ Gentle S A μ := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm N A
  rw [Sloped, Sys.source_mem_sys, a, gentle_perm]

namespace Sloped

theorem mono (x : Sloped S X μ) (l : μ ≤ ν) : Sloped S X ν := ⟨x.1, x.2.mono l⟩
theorem mul (x : Sloped S X μ) (y : Sloped S Y ν) : Sloped S (X * Y) (μ + ν) := by
  obtain ⟨N, A, N', A', R, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  rw [sys_mul n a n' a']
  rw [sloped_sys] at x y ⊢
  exact ⟨S.V.const.inf x.1 y.1, Class.sup _ x.2.1 y.2.1, x.2.2.sup y.2.2 x.2.1 y.2.1 a a'⟩

theorem pow (x : Sloped S X μ) {m : ℕ} (p : 0 < m) : Sloped S (X ^ m) (m * μ) := by
  induction m, p using Nat.le_induction with
  | base => simpa
  | succ m _ h => simpa [pow_succ, add_mul] using h.mul x

theorem sub (x : Sloped S X μ) (h : Y.IsSub S.V.const X) : Sloped S Y μ := by
  obtain ⟨C, N, A, c, -, rfl, rfl⟩ := h
  exact sloped_sys.2 ⟨c, (sloped_sys.1 x).2⟩

theorem fixed (x : Sloped S X μ) (p : 0 < X.rank) : S.Fixed X := by
  rw [← X.sys_source]
  exact Surf.fixed_sys.2 ⟨x.1, x.2.1.1, p, Class.inf _ (Surf.subsheaf_const x.1) x.2.1⟩

end Sloped

end SteinbergRankThree.Descent.Pieces
