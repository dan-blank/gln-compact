import GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open FormsAsCovers.Tests Filter Topology Space Sheaves Finset

variable {P Λ ι L Λ' ι' L' : Type} [PseudoMetricSpace Λ] [PseudoMetricSpace Λ'] {k : ℕ} {Y : Space P} {B B' D D' : P → ℝ}
  {A : Atlas Y k Λ ι L} {A' : Atlas Y k Λ' ι' L'} {N : A.Net} {N' : A'.Net} {f : L → ℝ} {f' : L' → ℝ} {t t' : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ}

variable (N f B) in
structure Valid : Prop where
  bounded : ∃ H m, N.Bounded H m
  admits : A.Admits f.support B 1
  concave : Y.ConvexOn {p | 0 < B p} (-B)
  rapid : N.Rapid f.support f

theorem Valid.additive (h : Valid B N f) : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (fun _ => True) a χ → T.Additive (T.LiesOn B) (N.test T f B χ) :=
  have ⟨_, _, b⟩ := h.bounded
  (N.isTest b h.admits h.concave h.rapid).mono fun _ ⟨_, k⟩ a χ t => (k a χ (t.mono (by simp))).2.1

variable (Y B t t') in
structure Agree (D : P → ℝ) : Prop where
  div : D ∈ Y.Div
  eq : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (fun _ => True) a χ → ∀ M, T.LiesOn (B ⊓ D) M → t T χ M = t' T χ M

variable (h : Valid B N f) (h' : Valid B' N' f')
include h h'

local notation "𝐀" => Agree Y (B ⊓ B') (fun T => N.test T f B) (fun T => N'.test T f' B')

theorem Valid.additive_sub : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (fun _ => True) a χ → T.Additive (T.LiesOn (B ⊓ B')) (N.test T f B χ - N'.test T f' B' χ) := by
  filter_upwards [h.additive, h'.additive] with T x y a χ t using ((x a χ t).mono fun _ m => m.mono (by simp)).sub ((y a χ t).mono fun _ m => m.mono (by simp))

theorem Valid.cover {κ : Type} [Fintype κ] {F : κ → P → ℝ} (z : ∀ i, 𝐀 (F i)) (d : D ∈ Y.Div) {c : ℝ} (one : 1 ≤ c) (le : ∀ p, 0 < D p → ∃ i, D p ≤ c * F i p) : 𝐀 D := by
  refine ⟨d, ?_⟩
  filter_upwards [h.additive_sub h', eventually_all.2 (z · |>.eq), eventually_cover F (inf_div (inf_div h.admits.div h'.admits.div) d) (z · |>.div) c
    fun p q => (le p (lt_min_iff.1 q).2).imp fun _ => min_le_of_right_le] with T add z cov a χ t M m
  exact sub_eq_zero.1 (cov _ ((add a χ t).mono fun _ m => m.mono fun _ _ => min_le_left ..)
    (fun i N m => sub_eq_zero.2 (z i a χ t N (m.mono fun _ _ => min_le_min_right _ (min_le_left ..)))) M m)

end FormsAsCovers.Boundary.Long.Mirror
