import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.KernelDifferences
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CanonicalLifts
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.K
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 EisensteinContinuation.C EisensteinContinuation.D
theorem mz {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H]
    [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] [LocallyCompactSpace N] [SecondCountableTopology H]
    {ν : Measure N} {E S W : Set N} (q : IsQ Γ N ν E)
    (hS : ∀ u ∈ E, ∃ γ : N, γ.1 ∈ Γ ∧ ∃ Y ∈ S, ∃ w ∈ W, u = γ * Y * w) (hc : ∀ Y ∈ S, ∀ w ∈ W, Y⁻¹ * w * Y ∈ W)
    {f : N → ℂ} (c : Continuous f) (hΓ : ∀ γ : N, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u)
    (hW : ∀ w ∈ W, ∀ u, f (u * w) = f u) {B : ℝ} {j : ℕ} (hB : ∀ l : List N, l.length = j + 1 → (∀ Y ∈ l, Y ∈ S) →
      ‖IteratedDifference₅ (l.map fun Y u => u * Y) f 1‖ ≤ B) : ‖f 1 - ∫ u in E, f u ∂ν‖ ≤ B := by
  have := q.prob
  refine mean_zero q.2.2.1 (S := S) (fun f => Continuous f ∧ (∀ γ : N, γ.1 ∈ Γ → ∀ u, f (γ * u) = f u) ∧
    (∀ w ∈ W, ∀ u, f (u * w) = f u) ∧ ∫ u in E, f u ∂ν = 0) (fun f h => ⟨q.integrableOn h.1, h.2.2.2⟩)
    (fun u hu => ?_) (fun f h Y hY => ⟨by have := h.1; fun_prop, fun γ a u => by simp only [mul_assoc, h.2.1 γ a],
      fun w a u => by
        beta_reduce
        rw [show u * w * Y = u * Y * (Y⁻¹ * w * Y) by group, h.2.2.1 _ (hc Y hY w a), h.2.2.1 w a], ?_⟩) B (j + 1)
    (fun u => f u - ∫ u in E, f u ∂ν) ⟨by fun_prop, fun γ a u => by simp only [hΓ γ a], fun w a u => by simp only [hW w a], ?_⟩
    fun l h1 h2 => ?_
  · obtain ⟨γ, a, Y, b, w, c, rfl⟩ := hS u hu
    exact ⟨Y, b, fun f h => by rw [h.2.2.1 w c, h.2.1 γ a]⟩
  · rw [integral_sub (q.integrableOn (by have := h.1; fun_prop)) (q.integrableOn h.1),
      q.integral_mul_right h.2.1, sub_self]
  · rw [integral_sub (q.integrableOn c) (integrable_const _)]; simp
  · rw [iteratedDifference_sub_const _ _ _ (by intro e; simp [List.map_eq_nil_iff.1 e] at h1)]; exact hB l h1 h2
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {f : AdelicMetaplecticGroup C M → ℂ} {m : SymplecticMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {σ : GA F S0 n → AdelicMetaplecticGroup C M}
theorem fin_comm {Y w : GA F S0 n} (hY : fiP Y = 1) (hw : w.1.1 = 1) : w * Y = Y * w := by
  have a : Y.1.2 = 1 := congrArg (·.1.2) hY
  have b : Y.2 = 1 := congrArg (·.2) hY
  exact Prod.ext (Prod.ext (by simp [hw]) (by simp [a])) (by simp [b])
theorem conj_unif {K W : Set (GA F S0 n)} (hK : IsCompact K) (hW : W ∈ 𝓝 1) :
    ∀ᶠ w in 𝓝 (1 : GA F S0 n), ∀ ω ∈ K, ω⁻¹ * w * ω ∈ W :=
  hK.eventually_forall_of_forall_eventually (P := fun w ω => ω⁻¹ * w * ω ∈ W) fun ω _ =>
    (show Continuous fun p : GA F S0 n × GA F S0 n => p.2⁻¹ * p.1 * p.2 by fun_prop).continuousAt.eventually
      (by simpa using hW)
end EisensteinContinuation.K
end
end
