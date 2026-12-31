import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Defs

set_option linter.unusedSectionVars false
noncomputable section
namespace SteinbergRankThree.Separation.JetDual
open GaussianFoundations Maass Maass.Adic Coordinates Filter Matrix MvPolynomial
open scoped Kronecker

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  {𝒜 : Adic σ F K} (T : JetDual 𝒜) (z : Fin 3 → F) (g : Addrˣ) {i : σ} {α : Type} [Fintype α]

theorem mem_of_le (q : T.Jet i) {n} (l : n ≤ q.1.2) : (q.1.1, n) ∈ jetsOf (stdLevel σ i) (σ.N i) T.thick :=
  ⟨q.2.1, (Nat.cast_le.2 (Finsupp.degree_mono l)).trans_lt q.2.2⟩

open Classical in
def scalar (f : Pol F) : Matrix (T.Jet i) (T.Jet i) F := .of fun p q =>
  if p.1.1 = q.1.1 ∧ p.1.2 ≤ q.1.2 then (shifted (site z (matL q.1.1)) f).coeff (q.1.2 - p.1.2) else 0

theorem mulMat_apply {α β : Type} (f : Matrix α β (Pol F)) (p q) : T.mulMat z (i := i) f p q = T.scalar z (f p.1 q.1) p.2 q.2 := rfl

theorem sum_scalar (h : D → Pol F) (f) (q : T.Jet i) :
    ∑ p : T.Jet i, (h p.1.1).coeff p.1.2 * T.scalar z f p q = (h q.1.1 * shifted (site z (matL q.1.1)) f).coeff q.1.2 := by
  classical
  simp only [scalar, of_apply, mul_ite, mul_zero, ← Finset.sum_filter, coeff_mul]
  refine Finset.sum_bij (fun p _ => (p.1.2, q.1.2 - p.1.2)) (by simp +contextual [add_tsub_cancel_of_le]) ?_ ?_ (by simp +contextual)
  · intro p a p' b e
    exact Subtype.ext (Prod.ext ((Finset.mem_filter.1 a).2.1.trans (Finset.mem_filter.1 b).2.1.symm) (congrArg Prod.fst e))
  · intro n m
    replace m : n.1 + n.2 = q.1.2 := by simpa using m
    exact ⟨⟨_, T.mem_of_le q (n := n.1) (m ▸ le_self_add)⟩, by simp [← m], by simp [← m]⟩

theorem scalar_mul (f f') : T.scalar z (i := i) (f * f') = T.scalar z f * T.scalar z f' := by
  classical
  ext p q
  have e (f q) : T.scalar z f p q = (if p.1.1 = q.1.1 then monomial p.1.2 1 * shifted (site z (matL q.1.1)) f else 0).coeff q.1.2 := by
    by_cases h : p.1.1 = q.1.1 <;> simp [scalar, h, coeff_monomial_mul']
  simp only [mul_apply, e f]
  rw [T.sum_scalar z fun a => if p.1.1 = a then monomial p.1.2 1 * shifted (site z (matL a)) f else 0, e]
  simp [mul_assoc]

theorem mulMat_mul (f f' : Matrix α α (Pol F)) : T.mulMat z (i := i) (f * f') = T.mulMat z f * T.mulMat z f' := by
  ext p q
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [mulMat_apply, ← mul_apply, ← scalar_mul]
  simp only [scalar, of_apply, mul_apply, map_sum, coeff_sum]
  split_ifs <;> simp

theorem mulMat_one [DecidableEq α] : T.mulMat z (i := i) (1 : Matrix α α _) = 1 := by
  ext ⟨u, ⟨a, n⟩, _⟩ ⟨v, ⟨b, k⟩, _⟩
  by_cases h : u = v
  · by_cases a = b <;> by_cases n ≤ k <;> simp [*, mulMat, one_apply, coeff_one, eq_comm (a := (0 : Fin 3 →₀ ℕ)), tsub_eq_zero_iff_le, le_antisymm_iff (a := n)]
  · simp [mulMat, h]

theorem bounded_projMat (c t) : Bounded (T.projMat g c t) := .of_le_one fun i u v => by
  simp only [projMat, diagonal_apply]; split_ifs <;> simp

abbrev pairing (w : ℝ) (i : σ) : Matrix (Idx (stdLevel σ) w i) (T.Jet i) F :=
  (jetRows z 0 (stdLevel σ) w (fun i => jetsOf (stdLevel σ i) (σ.N i) T.thick) i)ᵀ

variable {z} (hz : LinearIndependent ℚ_[ℓ] z) {ι : σ → Type} [∀ i, Fintype (ι i)] {w : ℝ} {f : ∀ i, Matrix (ι i) (ι i) (Pol F)}
include hz

theorem bounded_pairing (w) : Bounded (T.pairing z w) := (bounded_jetRows hz (isLevel_stdLevel σ).poly fun _ _ h => h.1).transpose

theorem bounded_mulMat (h : IsPolyMatrix z w f) : Bounded fun i => T.mulMat z (i := i) (f i) := by
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion hz
  obtain ⟨C, c⟩ := h.values
  refine ⟨3 * w * (B * 1) ^ 3 + 1 + C, ?_⟩
  filter_upwards [c, h.degree, eventually_size_le F (isLevel_stdLevel σ).poly zero_le_one (lt_add_one (3 * w * (B * 1) ^ 3))] with i c d e p q
  simp only [mulMat, of_apply]
  split_ifs
  · refine size_one_le_iff.1 ((e z b _ (d _ _)).trans ?_) _ q.2.2.1 _
    grw [size_zero_le_iff.2 (c _ _), add_mul _ C, Real.exp_add]
  · simp [Real.exp_nonneg]

end SteinbergRankThree.Separation.JetDual
