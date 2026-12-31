import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PatchTermOffCycles
import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.CuspDecay
import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.ClosedFormTest

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology Finset
open Polar (congruence Labels)
open Newton (Forms dom)
open Thom (scale)
open FormsAsCovers.Infinity.Norm (Setup Atlas Line jet Jet by₁ by₂ der hessianMatrix Dif)
open scoped ContDiff

variable {n m N : ℕ} {x : Point n} {δ y₀ : ℝ}

theorem summable_two : Summable fun i : ℕ => (((i : ℝ) + 2) ^ 2)⁻¹ := by
  simpa using (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 one_lt_two)

theorem exists_jet_smul {h : Point n → ℂ} (s : ContDiff ℝ ∞ h) (x) : ∃ Λ : Jet n →+ Jet n, Continuous Λ ∧
    ∀ u, ContDiff ℝ ∞ u → jet (fun y => h y • u y) x = Λ (jet u x) := by
  have c (a : Idx n → ℂ) : Continuous (by₁ a) := LinearMap.continuous_of_finiteDimensional _
  refine ⟨.mk' (fun w => (h x • w.1, h x • w.2.1 + by₁ (der false · h x) w.1, h x • w.2.2.1 + by₁ (der true · h x) w.1,
    h x • w.2.2.2 + by₁ (der false · h x) w.2.2.1 + (by₂ (hessianMatrix h x) w.1 - by₁ (der true · h x) w.2.1))) fun v w => ?_, ?_, fun u t => ?_⟩
  · simp only [by₂, Prod.fst_add, Prod.snd_add, map_add, smul_add, sum_add_distrib, Prod.mk_add_mk, Prod.mk.injEq, true_and]
    exact ⟨by abel, by abel, by abel⟩
  · have := c (der false · h x); have := c (der true · h x)
    simp only [AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk, by₂]; fun_prop
  simp only [jet, Norm.D₁_eq, Norm.D₂_eq, Norm.Dif_Dif_smul s t, Norm.Dif_smul s t, AddMonoidHom.mk'_apply]

theorem hasSum_jets {ψ : ℕ → Point n → ℂ} {u : ℕ → Point n → ExteriorFockSpace (Idx n)} {I : ℕ} {w} (a : ∀ i, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (ψ i) y)
    (b : ∀ j, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (u j) y) (one : ∀ᶠ y in 𝓝 x, ∑ i ∈ range I, ψ i y = 1 ∧ ∀ i ≥ I, ψ i y = 0)
    (s : HasSum (fun j => jet (u j) x) w) : HasSum (fun a : ℕ × ℕ => jet (fun y => ψ a.1 y • u a.2 y) x) w := by
  choose h sh eh using fun i => exists_smooth (a i)
  choose v sv ev using fun j => exists_smooth (b j)
  choose Λ c e using fun i => exists_jet_smul (sh i) x
  have total (j) : ∑ i ∈ range I, Λ i (jet (u j) x) = jet (u j) x := by
    have this (k : ℕ) : ∑ i ∈ range k, Λ i (jet (v j) x) = jet (fun y => ∑ i ∈ range k, h i y • v j y) x := by
      induction k with
      | zero => exact Norm.jet_zero.symm
      | succ k ih =>
        simp only [sum_range_succ]; rw [ih, ← e k _ (sv j)]
        exact (Norm.jet_add (.sum fun i _ => (sh i).smul (sv j)) ((sh k).smul (sv j))).symm
    rw [Norm.jet_congr (ev j), this]
    refine Norm.jet_congr ?_
    filter_upwards [one, (range I).eventually_all.2 fun i _ => eh i] with y one e
    rw [← sum_smul, ← sum_congr rfl e, one.1, one_smul]
  have each (i) : HasSum (fun j => Λ i (jet (u j) x)) (Λ i w) := s.map (Λ i) (c i)
  rw [s.unique (by simpa only [total] using hasSum_sum (s := range I) fun i _ => each i)]
  refine (hasSum_sum (s := range I) (f := fun i (a : ℕ × ℕ) => if a.1 = i then Λ i (jet (u a.2) x) else 0) fun i _ =>
    ((Prod.mk_right_injective i).hasSum_iff fun a m => if_neg fun e => m ⟨a.2, Prod.ext e.symm rfl⟩).1 (by simpa [Function.comp_def] using each i)).congr_fun fun a => ?_
  rw [sum_ite_eq]; split_ifs with m
  · rw [Norm.jet_congr (ev a.2), ← e _ _ (sv _)]; exact Norm.jet_congr ((eh _).smul (ev _))
  · exact (Norm.jet_congr (w := 0) (one.mono fun y z => by simp [z.2 a.1 (by simpa using m)])).trans Norm.jet_zero

variable {P : Type} [Grand.Limit.Divisors P] {Y : Tests.Space P} {F : Setup Y}

end FormsAsCovers.Infinity.Exact
