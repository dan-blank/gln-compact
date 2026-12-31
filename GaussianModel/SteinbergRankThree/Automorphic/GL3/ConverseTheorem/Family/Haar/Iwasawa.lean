import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Local

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory IwasawaMeasure
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r : ℕ} {H C : Set (G k n)} {μ : Measure (G k n)} [IsImaginaryQuadratic k]

variable (k n) in
theorem unimodular_univ : Unimodular (.univ : Set (G k n)) :=
  isOver_univ.unimodular_self (by simp) (by simp) fun g _ =>
    let ⟨u, hu, t, κ, hκ, e, _⟩ := iwasawa g
    ⟨u, ⟨hu, trivial⟩, t, κ, ⟨hκ, trivial⟩, e⟩
variable (k n) in
theorem unimodular_real : Unimodular (real k n : Set (G k n)) :=
  isOver_real.unimodular_self (fun _ => transp_mem_real) (fun _ ha _ hg => (real k n).mul_mem (mul_mem ha hg) (inv_mem ha))
    fun g hg => let ⟨u, hu, _, e⟩ := isCoordinates_real.dec g hg; ⟨u, hu, _, e⟩
omit [IsImaginaryQuadratic k] in
variable (k n) in
theorem unimodular_unipotent : Unimodular (unipotent k n) := by
  simpa using (isOver_univ (k := k) (n := n)).unimodular isClosed_univ
variable (k n) in
theorem unimodular_unipotent_real : Unimodular (unipotent k n ∩ real k n) := isOver_real.unimodular isClosed_realAdeles
theorem IsQuot.exists_measure_torus_le {δ : ℝ} (h : IsQuot (unipotent k n ∩ H) H μ)
    (hH : H = .univ ∧ δ = 2 ∨ H = real k n ∧ δ = 1) (hC : IsCompact C) : ∃ A : ℝ, ∀ x : Fin n → ℝ,
    μ {g | ∃ u ∈ unipotent k n ∩ H, ∃ c ∈ C, g = u * torus (fun i => realUnit k (x i) 1) * c} ≤
      .ofReal (A * Real.exp (δ * ∑ i, (2 * i.1 + 1 - n) * x i)) := by
  have e (x : Fin n → ℝ) : Real.exp (δ * ∑ i, (2 * i.1 + 1 - n) * x i) = weight fun i => Real.exp (δ * x i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_intCast, ← Real.exp_mul]
    push_cast
    ring_nf
  simp only [e]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hH
  · obtain ⟨s, fst, bij⟩ := exists_section k
    obtain ⟨A, le⟩ := (isCoordinates_univ fst bij).exists_measure_le (unimodular_univ k n) isOver_univ isAddHaar_top h hC
    exact ⟨A, fun x => by simpa using le (1, x)⟩
  · obtain ⟨A, le⟩ := isCoordinates_real.exists_measure_le (unimodular_real k n) isOver_real isAddHaar_real h hC
    exact ⟨A, fun x => by simpa using le (1, x)⟩

end AutomorphicGLn.Family
