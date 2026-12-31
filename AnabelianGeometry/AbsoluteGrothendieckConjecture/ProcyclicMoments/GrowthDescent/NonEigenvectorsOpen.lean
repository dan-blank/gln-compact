import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.VanishingOffEigenvectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem hom_eigenvalue_pow {W : Subgroup F} {T : MulAut F} (hT : Continuous T) (hK : Keeps T W)
    {y : F} {u : ℤ_[p]} (he : ∀ lam, IsHom p W lam → lam (T y) = u * lam y) :
    ∀ m : ℕ, ∀ lam, IsHom p W lam → lam ((T ^ m) y) = u ^ m * lam y := by
  intro m
  induction m with
  | zero => intro lam _; simp
  | succ m ih =>
    intro lam hlam
    have hg : IsHom p W (fun x => lam (T x)) := e_hom_T p T hT hK hlam
    have h1 := ih (fun x => lam (T x)) hg
    rw [pow_succ', MulAut.mul_apply, h1, he lam hlam]
    ring

theorem exists_chart_eq_one_add_sq_smul {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}
    (hπ : ∀ i, IsHom p V (π i)) (hsurj : ∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i)
    (hrep : ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x)
    (T : MulAut F) (hT : Continuous T) (hK : Keeps T V)
    (hsmall : ∀ i, ∀ x ∈ V, ‖π i (T x) - π i x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    ∃ L : Module.End ℤ_[p] (Lat p (Fin h)), ∀ x ∈ V,
      (fun i => π i (T x)) = One p 2 L (fun i => π i x) := by
  classical
  have hc := fun i => hrep _ (e_hom_T p T hT hK (hπ i))
  choose c hc using hc
  have hA : ∀ i, ∀ x ∈ V, π i (T x) = ∑ k, c i k * π k x := fun i x hx => hc i x hx
  choose e he1 he2 using fun k : Fin h => hsurj (Pi.single k 1)
  have hdiv : ∀ i k, ∃ b : ℤ_[p], c i k - (if i = k then 1 else 0) = (p : ℤ_[p]) ^ 2 * b := by
    intro i k
    have h1 := hsmall i (e k) (he1 k)
    rw [hA i (e k) (he1 k)] at h1
    have hsum : ∑ l, c i l * π l (e k) = c i k := by
      simp only [he2, Pi.single_apply]
      simp
    have hei : π i (e k) = if i = k then 1 else 0 := by
      rw [he2, Pi.single_apply]
    rw [hsum, hei] at h1
    have h2 : ‖c i k - (if i = k then 1 else 0)‖ ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ)) := by
      simpa using h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).mp h2)
    exact ⟨b, hb⟩
  choose B hB using hdiv
  refine ⟨Matrix.mulVecLin (Matrix.of fun i k => B i k), fun x hx => ?_⟩
  funext i
  rw [hA i x hx]
  simp only [ChartLinearAlgebra.One, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
    Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  have hck : ∀ k, c i k = (if i = k then 1 else 0) + (p : ℤ_[p]) ^ 2 * B i k := fun k => by
    rw [← hB i k]; ring
  simp only [hck, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

end Group

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
