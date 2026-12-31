import GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Slice
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E N O T X Y C : D} {θ φ α w q c ω m a b e A B : ℝ} {k n : ℕ} {g τ μ : D → ℝ}
open Shear (Natural IsTest)

theorem proj_le_width (h : σ.Between (φ - α) φ E) (p : 0 ≤ α) (l : α ≤ π) : σ.proj (φ - π / 2) E ≤ α * σ.mass E := by
  by_cases z : IsZero E; · simp [(σ.proj_additive _).zero z, σ.mass_zero z]
  obtain ⟨-, t, ⟨_, _⟩, e⟩ := σ.proj_sector h z
  grw [e, show t - (φ - π / 2) = π / 2 - (φ - t) by ring, cos_pi_div_two_sub, sin_le (by linarith), mul_comm, ← σ.norm_Z_le]; gcongr; linarith

variable (σ P) in
def Next (g τ : D → ℝ) (M : D) (n : ℕ) (a b e : ℝ) : Prop := ∀ ⦃φ X Y C⦄, IsExt X Y C → Made σ P φ M n X → Made σ P φ M n Y →
  σ.Between (φ - 5 * π / 6) φ X → σ.Between (φ - 5 * π / 6) φ Y → |τ C| ≤ a * σ.mass C + b * (g X + g Y) + e

theorem Next.good {M} (h : Next σ P g τ M (n + 1) a b e) (t : P.Gentle σ) (G : IsGauge σ P g w q c) (test : IsTest σ τ A) (q0 : 0 < q) (ω0 : 0 < ω)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (A0 : 0 ≤ A) : IsExt X Y C → Good σ φ (Made σ P φ M n) g ω X → Good σ φ (Made σ P φ M n) g ω Y →
      |τ C| ≤ a * σ.mass C + (14406 * c * (a + b + A) * ω + e) := by
  rintro ⟨u, _, s⟩ x y
  have pick {X} (x : g X ≤ ω) : ∃ j, σ.mass (P.fib j X) < 2 * ω / q :=
    exists_lt_of_ciInf_lt ((lt_div_iff₀' (a := P.vert σ X) q0).2 (by linarith [G.ge X, mul_nonneg G.w_nonneg (σ.mass_nonneg X)]))
  obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (pick x.gauge) (pick y.gauge)
  obtain ⟨θ, ⟨l, l'⟩, k⟩ := exists_cuts σ (fun b : Bool => P.x (cond b i j) (cond b X Y)) (c := fun _ => 2 * ω / q) (fun _ => by positivity)
    (Bool.rec hj.le hi.le) one_half_pos (φ - 5 * π / 6) 0
  have top : θ ≤ φ - 2 * π / 3 := by linarith [pi_gt_three]
  have cω := le_mul_of_one_le_left ω0.le G.one_le
  have key (b) (x : g (cond b X Y) ≤ ω) : g (σ.hi θ (cond b X Y)) ≤ 7203 * (c * ω) := by
    have := k 0 le_rfl b
    rw [Nat.cast_zero, zero_mul, add_zero] at this
    linarith [G.le₃ (σ.isExt θ (cond b X Y)), G.lo (θ := θ) (k := 7200) x (by grw [P.vert_le σ (cond b i j), t.fib_lo, this]; field_simp; norm_num)]
  have := h (ext_cone (σ.hiMap θ u)) (x.mem.hi θ (by angles)) (y.mem.hi θ (by angles)) (x.below.between_hi θ).mono (y.below.between_hi θ).mono
  have cut := (ext_cut σ θ u).iso₂ s.coneIso
  have small : σ.mass (cone (σ.loMap θ u)) ≤ 2 * (c * ω) := (σ.isNorm.le₃ (ext_cone _)).trans
    ((add_le_add ((low_mono σ X _ _ top).trans x.low) ((low_mono σ Y _ _ top).trans y.low)).trans (by linarith))
  have kx : g (σ.hi θ X) ≤ _ := key true x.gauge
  have ky : g (σ.hi θ Y) ≤ _ := key false y.gauge
  grw [test.additive cut, abs_add_le, this, test.bound, σ.isNorm.le₃ cut, small, kx, ky]
  linarith [mul_nonneg (add_nonneg a0 A0) (ω0.le.trans cω)]

variable (σ P) in
structure Roof (k : ℕ) (η : ℝ) (f : O ⟶ X ⊞ X) : Prop where
  graph : σ.mass (cone (f ≫ biprod.fst)) ≤ η
  spans : ∃ (T : D) (n : ℕ) (γ : Fin n → (T ⟶ O)) (ν : Fin n → _), (∀ i, Natural (P.T k) (ν i)) ∧ σ.mass (cone (∑ i, γ i ≫ f ≫ ν i _)) ≤ η

end FormsAsCovers.Rate.Fast
