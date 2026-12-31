import GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Main

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations.Galois Maass Finset 𝔸 Far
open GaussianFoundations hiding Spot red
open GaussianFoundations.Motives (Qbar)
open FormsAsCovers.Blur.Contact (red)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {p : Nat.Primes} {𝕜 : Residue (matrices L) p} {δ N ε q : ℝ}

variable (Y : Cycle n 𝕜 σ) (v : Spot (matrices L) p) (w : Pos) (l : Cond n)

omit [DecidableEq σ] in
theorem Cycle.exists_member (x d : σ → Qbar) : ∃ G, (line (matrices L)).Member (levels (matrices L)).sites
    ((p : ℕ) ^ v.level * Y.scale * ∑ t ∈ vectors Y.g l.1, max (l.1 (address Y.g t)) 0) (2 * #(vectors Y.g l.1) / ((p : ℕ) ^ v.level * Y.scale * (w * density Y.g)))
    (fun c => Y.model v (x + c • d) w l) G := by
  have := p.2.pos; have := Y.pos; have := w.2; have := density_pos Y.g
  have z : 0 < (p : ℕ) ^ v.level * Y.scale * (w * density Y.g) := by positivity
  have sc := (levels (matrices L)).scale_width z
  obtain ⟨G, m, -⟩ := Gauss.exists_member ((levels (matrices L)).frame _) (z.trans_eq sc.symm) (l.2 / w) (vectors Y.g l.1) (Y.point x).site
    (FarPoint.site ⟨Y.g, ∑ j, d j • Y.dir j⟩) fun t => l.1 (address Y.g t) / (w * density Y.g)
  have site (c : Qbar) : (Y.point (x + c • d)).site = fun t => (Y.point x).site t + c * FarPoint.site ⟨Y.g, ∑ j, d j • Y.dir j⟩ t := by
    ext; simp [FarPoint.site, point, chart, add_mul, mul_add, sum_add_distrib, mul_sum, add_assoc, mul_assoc, mul_left_comm]
  simp only [model, modelAt_eq _ Y.pos, FarPoint.frame, site]
  refine ⟨G, m.mono ((levels _).sites_frame _).le (le_of_eq ?_) (by rw [sc])⟩
  rw [sc, mul_assoc, mul_sum _ _ (w * density Y.g)]; congr 2; ext
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_div_cancel₀ _ (by positivity)]

end FormsAsCovers.Blur.Gauss
