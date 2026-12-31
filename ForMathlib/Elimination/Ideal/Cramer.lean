import ForMathlib.Elimination.Size
import ForMathlib.LinearAlgebra.Determinant.Cramer
import ForMathlib.LinearAlgebra.SmallEntries.Relations
import ForMathlib.Polynomial.Homogeneous.Direction

namespace Size

open MvPolynomial Set

variable {k : Type*} [Field k] {σ : GrowthScale} {s g g' n : ℕ}

theorem card_support_le_of_totalDegree_le {R τ : Type*} [CommSemiring R] [Fintype τ]
    {P : MvPolynomial τ R}
    (card : Fintype.card τ ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) : P.support.card ≤ σ (s + 2) :=
  (card_support_le_pow_of_totalDegree_le deg).trans <|
    GrowthScale.pow_le_size_succ_of_le_dim (GrowthScale.add_le le_rfl (σ.one_le s))
      (σ.le_dim_of_level_le card s.le_succ)

section Cramer

variable {K ι : Type*} [Field K] {S : Set K}

theorem hasSmallLinearRelations_pi (ρ : Type*) (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S)
      {f : ρ → K | ∀ r, f r ∈ smallPolyValues g S} := by
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv free c hc ↦ ?_⟩
  obtain ⟨J, ne⟩ :=
    (Matrix.of v).transpose.exists_submatrix_id_det_ne_zero (Matrix.mulVec_injective_iff.2 free)
  let M := (Matrix.of v).submatrix id J
  have det_mem {N : Matrix (Fin m) (Fin m) K} (hN : ∀ i j,
    N i j ∈ smallPolyValues g S) : N.det ∈ smallPolyValues g' S :=
    smallPolyValues_mono
      (by nlinarith : m * (g + m) ≤ g') subset_rfl (det_mem_smallPolyValues_mul hN)
  refine ⟨M.det, det_mem fun i j ↦ hv i _, M.det_transpose ▸ ne, fun i ↦ ?_⟩
  have row (j) : (∑ l, c l • M l) j ∈ smallPolyValues g S := by
    simpa [M] using neg_mem_smallPolyValues (hc (J j))
  have eq : (M.updateRow i (∑ l, c l • M l)).det = M.det * c i :=
    (M.det_updateRow_sum i c).trans (mul_comm ..)
  exact eq ▸ det_mem fun l j ↦ M.updateRow_apply ▸ ite_mem.2 ⟨fun _ ↦ row j, fun _ ↦ hv l _⟩

theorem _root_.GrowthScale.two_mul_sq_le (σ : GrowthScale) (s : ℕ) : 2 * σ s ^ 2 ≤ σ (s + 2) :=
  GrowthScale.mul_le (σ.two_le _) (GrowthScale.pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s))

theorem hasSmallLinearRelations_smallPolysOver (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S) (smallPolysOver g S ι) :=
  ((hasSmallLinearRelations_pi _ le).preimage (.pi (lcoeff K)) fun _ _ eq ↦
    MvPolynomial.ext _ _ (congrFun eq)).mono
    subset_rfl fun _ ↦ coeff_mem_smallPolyValues

end Cramer

section Equations

variable {A ι : Type*} [CommRing A] [Algebra k A] {S : Set k} {W : Set A} {w : ι → A}
    {P : MvPolynomial ι k}

section Monomials

variable {R : Type*} [CommRing R] [Algebra R A] {P : MvPolynomial ι R}

theorem aeval_monomial_mem_smallPolyValues (hw : range w ⊆ W) (deg : P.totalDegree ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ P.support) : aeval w (monomial m (1 : R)) ∈ smallPolyValues g W :=
  map_mem_smallPolyValues (aeval w) (by simpa [MapsTo, range_subset_iff] using hw) <| zero_add g ▸
    monomial_mem_smallPolysOver_add (S := ∅) one_mem_smallPolyValues
      ((le_totalDegree hm).trans deg)

end Monomials

variable [Fintype ι]

section Kernel

variable {M : Type*} [AddCommGroup M] [Module k M] {V : Set M} {t : ℕ}
  {L : MvPolynomial ι k →ₗ[k] M}

theorem _root_.HasSmallLinearRelations.mem_span_smallPolysOver
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S) V) (le : s ≤ t)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s)
    (monomials : ∀ m ∈ P.support, L (monomial m 1) ∈ V) (zero : L P = 0) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (t + 2)) S ι | Q.support ⊆ P.support ∧ L Q = 0} := by
  refine Submodule.span_mono ?_ <| rel.mem_span_small_ker_of_map_eq_zero (basisMonomials ι k) L
    (Nat.le_succ_of_le (card_support_le_of_totalDegree_le card deg))
    (fun m hm ↦ monomials m (mem_support_iff.2 hm)) zero
  rintro Q ⟨coeff_mem : ∀ m, Q.coeff m ∈ smallPolyValues (σ t) S, support, Q_zero⟩
  have degree : Q.totalDegree ≤ σ t :=
    σ.le_size_of_level_le ((totalDegree_le_of_support_subset support).trans deg) le
  exact ⟨mem_smallPolysOver_of_coeff (σ.le_size_of_le_dim card le) degree coeff_mem,
    support, Q_zero⟩

end Kernel

end Equations

end Size
