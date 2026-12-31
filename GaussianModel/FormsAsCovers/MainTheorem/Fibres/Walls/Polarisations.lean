import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Main

namespace FormsAsCovers.Summit.Model.IsGrid
open Grand.Limit Filter Topology Finset Real
open Transport (Polar)

variable {P : Type} [Divisors P] {d r : ℕ} {X : Model P d} {U f : P → ℝ} {s : Fin r → P → ℝ} {δ : ℝ} (G : X.IsGrid f s)
include G

theorem eventually_shape : ∀ᶠ k in atTop, ∀ B ≥ (0 : ℝ), ∀ t ≥ (0 : Fin r → ℝ), X.IsShape k k (B • f + ∑ j, t j • s j) := by
  have (S : Finset (Fin r)) : X.AreShapes fun x : Set.Ici (0 : ℝ × (Fin r → ℝ)) => x.1.1 • f + ∑ j ∈ S, x.1.2 j • s j := by
    induction S using Finset.cons_induction with
    | empty => simpa using G.first.areShapes.smul fun x : Set.Ici (0 : ℝ × (Fin r → ℝ)) => x.2.1
    | cons j S _ k => simpa only [sum_cons, add_left_comm] using ((G.segment j).areShapes.smul fun x : Set.Ici (0 : ℝ × (Fin r → ℝ)) => x.2.2 j).add k
  exact (this univ).eventually.mono fun _ h B p t q => h ⟨(B, t), p, q⟩

variable (big : X.IsBig U) (maj : majorant ∈ Deg ⟨U, big.convex⟩)
include maj

theorem exists_polar_wall (pos : 0 < δ) (q : ℝ) : ∃ n e, ∃ γ > 0, ∀ᶠ M : ℕ in atTop, ∀ w > 0, ∃ Z, 0 ≤ Z ∧ Dominates (δ • U) Z ∧ ∃ N : ℝ,
    ∀ ⦃H⦄ ⦃h F : Deg H⦄ ⦃g : ℕ⦄ ⦃B⦄ ⦃t c : Fin r → ℝ⦄ ⦃W E⦄, N ≤ g → B ∈ Set.Icc 0 (q * g) → (∀ j, N ≤ t j) → c ∈ Set.Icc 0 t →
      X.IsWall ((g : ℝ) • f + w • ∑ j, t j • s j) (∑ j, c j • s j) W → IsConvex E → E ∈ Set.Icc 0 ((γ * w) • majorant) →
      h.1 = U + (B • f + ∑ j, t j • s j) + W + E → F.1 = (M * g : ℝ) • f → ∃ m : Z ∈ Deg H, Nonempty (Polar X n e w h F ⟨Z, m⟩) := by
  obtain ⟨k, shape, one, large⟩ := (G.eventually_shape.and (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop 1).and (eventually_ge_atTop q)))).exists
  obtain ⟨⟨n, e, main⟩, C, C0, tiny⟩ := And.intro (G.exists_polar big maj pos k) (big.exists_pseudo Divisors.majorant_mem)
  refine ⟨n, e, (2 * C)⁻¹, by positivity, main.mono fun M main w w0 => (main w w0).imp fun Z => .imp_right <| .imp_right <| .imp
    fun N main H h F g B t c W E fast mB long mc wall cE mE eq eF => ?_⟩
  have t0 := mc.1.trans mc.2
  have sum {t : Fin r → ℝ} (z : 0 ≤ t) p : 0 ≤ (∑ j, t j • s j) p := sum_nonneg (fun j _ => smul_nonneg (z j) (G.segment j).1) p
  have split : ∑ j, (t + c) j • s j = ∑ j, t j • s j + ∑ j, c j • s j := by simp [add_smul, sum_add_distrib]
  have f0 p : 0 ≤ B * f p := mul_nonneg mB.1 (G.first.1 p)
  have low p : U p + (∑ j, t j • s j) p ≤ h.1 p := by have := wall.2 p; have := mE.1 p; rw [eq]; dsimp at *; linarith [f0 p]
  replace main := @main H h F g _ ⟨shape B mB.1 (t + c) (add_nonneg t0 mc.1), fast, t + c, fun j => le_add_of_le_of_nonneg (long j) (mc.1 j),
    le_add_of_nonneg_left f0, .of_nonneg fun p => by
      have := mul_le_mul_of_nonneg_right (mB.2.trans (mul_le_mul_of_nonneg_right large g.cast_nonneg)) (G.first.1 p)
      have := le_mul_of_one_le_left (sum (add_nonneg t0 mc.1) p) one
      dsimp at *; linarith [majorant_pos p]⟩
  refine main ⟨fun p => (add_nonneg (big.2 p) (sum t0 p)).trans (low p), ?_, ?_, ?_⟩ eF
  · refine Set.mem_of_eq_of_mem ?_ (Divisors.add_mem (G.convex_box (add_nonneg mB.1 g.cast_nonneg) (sub_nonneg.2 <| mc.2 ·))
      (Divisors.smul_mem zero_le_two (Divisors.add_mem wall.1 cE)))
    simp only [eq, split, sub_smul, sum_sub_distrib]; module
  · have quarter := big.smul (div_pos w0 four_pos)
    refine ((wall.le one_pos quarter).add (tiny (t := (2 * C)⁻¹ * w) (by positivity) quarter)).mono fun p => ?_
    have x := mE.2 p; have y := congrFun eq p
    have z : (2 * C)⁻¹ * w * (C * U p) = w / 2 * U p := by field_simp
    rw [split]; dsimp at x y ⊢; linarith [mul_le_mul_of_nonneg_left (low p) w0.le]
  refine (wall.ge one_pos (big.smul w0)).mono fun p => ?_
  have x := mE.1 p; have y := congrFun eq p
  rw [split]; dsimp at x y ⊢; linarith [mul_le_mul_of_nonneg_left (low p) w0.le]

end FormsAsCovers.Summit.Model.IsGrid
