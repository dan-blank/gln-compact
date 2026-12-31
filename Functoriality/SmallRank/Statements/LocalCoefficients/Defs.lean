import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.TwistedGeometricLemma
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.EventuallyConstantIntegrals
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open MeasureTheory Topology Set
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficientsStatement
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset LocalFactorsTheory
structure Par (G H : Type) [Group G] [Group H] where
  ι : H →* G
  N : Subgroup G
  OppositeUnipotent : Subgroup G
  K : Subgroup G
section defs
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]
def Par.P (D : Par G H) : Subgroup G := D.ι.range ⊔ D.N
def Par.opp (D : Par G H) : Par G H := ⟨D.ι, D.OppositeUnipotent, D.N, D.K⟩
structure Par.Ok (D : Par G H) : Prop where
  emb : IsClosedEmbedding D.ι
  cN : IsClosed (D.N : Set G)
  cNb : IsClosed (D.OppositeUnipotent : Set G)
  nN : ∀ h, ∀ u ∈ D.N, D.ι h * u * (D.ι h)⁻¹ ∈ D.N
  nNb : ∀ h, ∀ u ∈ D.OppositeUnipotent, D.ι h * u * (D.ι h)⁻¹ ∈ D.OppositeUnipotent
  bN : Big D.N
  bNb : Big D.OppositeUnipotent
  cP : IsClosed (D.P : Set G)
  cPb : IsClosed (D.opp.P : Set G)
  op : IsOpenEmbedding fun p : H × D.N × D.OppositeUnipotent => D.ι p.1 * p.2.1.1 * p.2.2.1
  oK : IsOpen (D.K : Set G)
  cK : IsCompact (D.K : Set G)
  iw : ∀ g, ∃ p ∈ D.P, ∃ k ∈ D.K, g = p * k
  padic_group_auxiliary_property : ∀ g, ∃ p ∈ D.opp.P, ∃ k ∈ D.K, g = p * k
  lev : ∀ h, ∀ u ∈ D.N, D.ι h * u ∈ D.K → D.ι h ∈ D.K
  level_mem_of_mul_opposite : ∀ h, ∀ u ∈ D.OppositeUnipotent, D.ι h * u ∈ D.K → D.ι h ∈ D.K
  sm : ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s
variable [MeasurableSpace G]
end defs
end LocalCoefficientsStatement
end
end
section
open Topology Set Filter Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficientsStatement.LocalCoefficientFormulas
open LocalFactorsTheory
variable {q : ℝ} {f g : ℂ → ℂ}
theorem q_ne (hq : 1 < q) : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
theorem ofReal_cpow_ne_zero_of_one_lt (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, q_ne hq]
theorem l1_const (c : ℂ) : IsLaurentPolynomialInPower q fun _ => c := ⟨C c, 0, by simp⟩
theorem laurent_ofReal_cpow : IsLaurentPolynomialInPower q fun s => (q : ℂ) ^ s := ⟨X, 0, by simp⟩
theorem l1_add (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) : IsLaurentPolynomialInPower q fun s => f s + g s := by
  obtain ⟨P, N, h⟩ := a; obtain ⟨Q, M, k⟩ := b
  refine ⟨P * X ^ M + Q * X ^ N, N + M, fun s => ?_⟩
  simp only [eval_add, eval_mul, eval_pow, eval_X, ← h, ← k]; ring
theorem l1_mul (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) : IsLaurentPolynomialInPower q fun s => f s * g s := by
  obtain ⟨P, N, h⟩ := a; obtain ⟨Q, M, k⟩ := b
  refine ⟨P * Q, N + M, fun s => ?_⟩
  simp only [eval_mul, ← h, ← k]; ring
theorem l1_sub (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) : IsLaurentPolynomialInPower q fun s => f s - g s := by
  simpa [sub_eq_add_neg] using l1_add a (l1_mul (l1_const (-1)) b)
theorem l1_pow (a : IsLaurentPolynomialInPower q f) (n : ℕ) : IsLaurentPolynomialInPower q fun s => f s ^ n := by
  induction n with
  | zero => simpa using l1_const 1
  | succ n h => simpa [pow_succ] using l1_mul h a
theorem l1_sum {ι : Type} (t : Finset ι) {F : ι → ℂ → ℂ} (a : ∀ i, IsLaurentPolynomialInPower q (F i)) :
    IsLaurentPolynomialInPower q fun s => ∑ i ∈ t, F i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using l1_const 0
  | insert i t hi h => simpa [Finset.sum_insert hi] using l1_add (a i) h
theorem l1_mono (hq : 1 < q) (j : ℤ) : IsLaurentPolynomialInPower q fun s => (q : ℂ) ^ (j * s) := by
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa [Complex.cpow_nat_mul] using l1_pow (laurent_ofReal_cpow (q := q)) n
  · refine ⟨1, n, fun s => ?_⟩
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ (q_ne hq)]; simp
theorem differentiable_ofReal_cpow_of_one_lt (hq : 1 < q) : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ s :=
  differentiable_id.const_cpow (Or.inl (q_ne hq))
theorem l1_diff (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) : Differentiable ℂ f := by
  obtain ⟨P, N, h⟩ := a
  have : f = fun s => P.eval ((q : ℂ) ^ s) / ((q : ℂ) ^ s) ^ N :=
    funext fun s => (eq_div_iff (pow_ne_zero _ (ofReal_cpow_ne_zero_of_one_lt hq s))).2 (h s)
  rw [this]
  exact (P.differentiable.comp (differentiable_ofReal_cpow_of_one_lt hq)).div ((differentiable_ofReal_cpow_of_one_lt hq).pow N) fun s => pow_ne_zero _ (ofReal_cpow_ne_zero_of_one_lt hq s)
theorem analyticAt_of_laurent (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (s : ℂ) : AnalyticAt ℂ f s := (l1_diff hq a).analyticAt s
theorem laurent1_eq_of_frequently_eq (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) {z : ℂ} (h : ∃ᶠ s in 𝓝[≠] z, f s = g s) (s) :
    f s = g s :=
  congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun s _ => analyticAt_of_laurent hq a s) (fun s _ => analyticAt_of_laurent hq b s) h) s
theorem l1_ext (hq : 1 < q) (a : IsLaurentPolynomialInPower q f) (b : IsLaurentPolynomialInPower q g) {x : ℝ} (h : ∀ s : ℂ, x < s.re → f s = g s) (s) :
    f s = g s := by
  refine laurent1_eq_of_frequently_eq hq a b (z := (x + 1 : ℝ)) (Eventually.frequently (nhdsWithin_le_nhds ?_)) s
  exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)) h
end LocalCoefficientsStatement.LocalCoefficientFormulas
end
end
