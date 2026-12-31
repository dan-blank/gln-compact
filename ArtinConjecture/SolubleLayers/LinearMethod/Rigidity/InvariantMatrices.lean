import ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.DominantValuation
import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Blocks

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can Finset

set_option linter.unusedSectionVars false
variable {K K' Q H H' ι σ : Type} [Field K] [Field K'] [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι] [Fintype H] [DecidableEq H]
  [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype σ] {φ : H' →* H}

theorem connected_of_rigid {M : Matrix ι ι K} (h : Rigid M) : Connected (pminor M) := fun X hX x hx y => by_contra fun hy => by
  obtain ⟨N, z, e⟩ : ∃ N : Matrix ι ι K, (∀ a ∈ X, ∀ b ∉ X, N a b = 0) ∧ ∀ a b, a ∉ X ∨ b ∈ X → N a b = M a b :=
    ⟨of fun a b => if a ∉ X ∨ b ∈ X then M a b else 0, by simp +contextual, fun _ _ k => if_pos k⟩
  suffices pminor N = pminor M by
    obtain ⟨a, ha, b, hb, n⟩ := (h.of_spec (G := N) (this ▸ .refl _)).irred X ⟨x, hx⟩ ⟨y, hy⟩
    exact n (z a ha b hb)
  ext J
  have e1 : pminor N (J ∩ X) = pminor M (J ∩ X) := congrArg det (Matrix.ext fun _ b => e _ _ (.inr (mem_inter.1 b.2).2))
  have e2 : pminor N (J \ X) = pminor M (J \ X) := congrArg det (Matrix.ext fun a _ => e _ _ (.inl (mem_sdiff.1 a.2).2))
  rw [hX, ← e1, ← e2]
  simp only [pminor]
  rw [← det_piecewise_one_eq_submatrix_det, ← det_piecewise_one_eq_submatrix_det, ← det_piecewise_one_eq_submatrix_det, ← det_mul]
  refine congrArg det (Matrix.ext fun a b => ?_)
  by_cases h1 : a ∈ J
  · by_cases h2 : a ∈ X
    · refine Eq.trans (b := ∑ c, N a c * (1 : Matrix ι ι K) c b) (by simp [h1, Matrix.one_apply]) (sum_congr rfl fun c _ => ?_)
      by_cases h3 : c ∈ X
      · simp [h1, h2, h3]
      · simp [h1, h2, z a h2 c h3]
    · simp [Matrix.mul_apply, h1, h2, Matrix.one_apply]
  · simp [Matrix.mul_apply, h1, Matrix.one_apply]

theorem IsNotDiagonallySymmetrizable.map {M : Matrix ι ι K} (h : IsNotDiagonallySymmetrizable M) (j : K →+* K') : IsNotDiagonallySymmetrizable (M.map j) := fun d hd a => by
  let := j.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => h (l ∘ d) (fun a b => ?_) a
  have : M a b • d b = M b a • d a := (hd a b).trans (mul_comm _ _)
  simpa [mul_comm] using congrArg l this

variable [IsAlgClosed K]

variable (φ) in
def IsInv (M : Matrix (Q × H') (Q × H') K) : Prop := ∀ (δ : φ.ker) q q' x y, M (q, δ * x) (q', δ * y) = M (q, x) (q', y)

variable {M : Matrix (Q × H') (Q × H') K} (surj : Function.Surjective φ) (prime : (Nat.card φ.ker).Prime)
include surj prime

theorem IsInv.cover (h : IsInv φ M) {s : H → H'} (hs : ∀ x, φ (s x) = x) : Cover (blk M s (1 : φ.ker →* K)) M φ := by
  refine ⟨surj, prime, h, fun q q' x y => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_ker (hs (φ x)).symm
  obtain ⟨ε, hε⟩ := exists_ker (hs (φ y))
  exact Fintype.sum_equiv ((Equiv.mulRight ε).trans (.mulLeft γ)) _ _ fun δ => by rw [← h γ]; simp [mul_assoc, hγ, hε]

theorem IsInv.exists_cover [CharZero K] (h : IsInv φ M) {G : Matrix (Q × H) (Q × H) K} (r : Rigid G) {a : σ → Finset (Q × H) → K}
    (one : ∀ i, a i ∅ = 1) (artin : ∀ t, ev (pminor M) (t ∘ Prod.map id φ) = ∏ i, ev (a i) t) {i} (e : pminor G = a i) :
    ∃ G', pminor G' = pminor M ∧ Cover G G' φ := by
  choose s hs using id surj
  obtain ⟨η, ⟨inj, -⟩, -⟩ := exists_chars K prime
  have : Nontrivial (Q × H) := Finite.one_lt_card_iff_nontrivial.1 (by have := r.four; omega)
  obtain ⟨k, hk⟩ := Connected.factor (b := fun i => pminor (blk M s (η i))) one (fun _ => det_isEmpty)
    (fun t => (((h.cover surj prime hs).prod_blk hs inj t).trans (artin t)).symm) (e ▸ connected_of_rigid r)
  generalize η k = θ at hk
  have θ0 (δ) : θ δ ≠ 0 := ((Group.isUnit δ).map θ).ne_zero
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Q × H' → K, (∀ a, c a ≠ 0) ∧ (∀ q x, c (q, s x) = 1) ∧ ∀ q x (δ : φ.ker), c (q, δ * x) = (θ δ)⁻¹ * c (q, x) := by
    refine ⟨fun a => (θ ⟨a.2 * (s (φ a.2))⁻¹, by simp [hs]⟩)⁻¹, by simp [θ0], fun q x => ?_, fun q x δ => ?_⟩
    · rw [inv_eq_one, ← θ.map_one]; congr; simp [hs]
    · dsimp only; rw [← mul_inv, ← θ.map_mul]; congr 2; ext; simp [φ.mem_ker.1 δ.2, mul_assoc]
  have cov := IsInv.cover (M := ArtinSoluble.G.gauge c M) surj prime (fun δ q q' x y => by
    simp only [ArtinSoluble.G.gauge, of_apply, hc, h δ]; field_simp [θ0]) hs
  rw [show blk (ArtinSoluble.G.gauge c M) s (1 : φ.ker →* K) = blk M s θ by ext; simp [blk, ArtinSoluble.G.gauge, hc, c1]] at cov
  obtain ⟨t, d, d0, rfl⟩ : ∃ t d, (∀ i, d i ≠ 0) ∧ G = act t d (blk M s θ) := by
    obtain ⟨d, d0, k | k⟩ := ArtinSoluble.G.hartfiel_loewy (G := G) (r.of_spec (G := blk M s θ) (by rw [hk, e]; exact .refl _)) (e.trans hk.symm)
    exacts [⟨false, d, d0, k⟩, ⟨true, d, d0, k⟩]
  exact ⟨_, (pminor_act (fun _ => d0 _) _ _).trans (pminor_gauge c0 M), cov.act t d⟩

end ArtinSoluble.L.GaugeRigidity
