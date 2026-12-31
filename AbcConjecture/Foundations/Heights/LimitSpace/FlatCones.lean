module

public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.Heights.Variables.Shear

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

theorem lev_succ {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : lev a l = a l + lev a (l + 1) := by
  rw [lev, lev, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem lev_add {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : lev (a + a') l = lev a l + lev a' l := by
  rw [lev, lev, lev, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem sum_gram {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * gram σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, gram, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
namespace LimData
variable {R : Regime} (W : LimData R)
def Fam {σ : Type} [Fintype σ] (R : Regime) (Z : σ → IntVariableSeq) : Prop := (∀ α, ∃ z, R.HasSize (Z α) z) ∧ R.IndepRes Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → IntVariableSeq}
theorem Fam.of_config {z} (h : R.Config Z z) : Fam R Z := ⟨fun α => ⟨_, h.hasSize α⟩, h.indepRes'⟩
theorem Fam.loc (h : Fam R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem Fam.comp (h : Fam R Z) (e : τ ↪ σ) : Fam R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.loc e⟩
theorem Fam.shear [DecidableEq σ] (h : Fam R Z) {α γ : σ} (hne : α ≠ γ) {β χ : IntegerSeq} (hβ : R.Exp β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.HasSize (β • Z α + χ • Z γ) z) :
    Fam R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.shear h.loc hne hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem g_zero (g : GroupSeq) : g • (0 : W.X) = 0 := by
  rw [← BoxCone.zero_smul' (0 : W.X), W.g_smul, BoxCone.zero_smul', BoxCone.zero_smul']
theorem g_dist (g : GroupSeq) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, BoxCone.dist_sq, BoxCone.dist_sq, W.inner_smul_invariant, W.inner_smul_invariant, W.inner_smul_invariant]
theorem K_smul (h : Fam R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  rw [← hc, c.comb_smul]
theorem inner_cone_cone (h : Fam R Z) (a b) : ip (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  rw [← hc, c.innerComb, sum_gram]
theorem continuous_K (h : Fam R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  exact hc ▸ c.continuous_comb
theorem K_reindex (h : Fam R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.K_sub Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem inv {Z' : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.SameLaw Z Z') :
    ∃ g : GroupSeq, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.HasSize (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := Regime.match_sameLaw l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.K_g _ g a hf]
  exact W.K_almostEq _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (JetTheory.Loc.pi fun α => l' α i).comp (f γ i)) fun γ => Regime.AlmostEqual.comp hg (f γ)
end LimData

end AbcFoundations.Heights
