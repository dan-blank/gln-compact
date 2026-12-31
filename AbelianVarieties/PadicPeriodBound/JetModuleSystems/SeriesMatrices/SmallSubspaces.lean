import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.LaurentMatrices
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.SectionBound

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
variable {k K σ τ J E : Type} [Field k] [Field K] [Fintype σ] [Fintype τ] [AddCommGroup E] [Module K E]
def cod (U : Submodule k (σ → k)) : ℝ := card σ - finrank k U
theorem cod_top : cod (⊤ : Submodule k (σ → k)) = 0 := by simp [cod]
theorem cod_anti {U U' : Submodule k (σ → k)} (h : U ≤ U') : cod U' ≤ cod U := sub_le_sub_left (Nat.cast_le.2 (Submodule.finrank_mono h)) _
theorem cod_nn (U : Submodule k (σ → k)) : 0 ≤ cod U := cod_top.ge.trans (cod_anti le_top)
theorem cod_inf (U U' : Submodule k (σ → k)) : cod (U ⊓ U') ≤ cod U + cod U' := by
  have := congrArg (Nat.cast (R := ℝ)) (Submodule.finrank_sup_add_finrank_inf_eq U U')
  have c := cod_nn (U ⊔ U')
  simp only [cod, Nat.cast_add] at *; linarith
theorem cod_ker {F : Type} [AddCommGroup F] [Module k F] (f : (σ → k) →ₗ[k] F) : cod (LinearMap.ker f) = finrank k (LinearMap.range f) := by
  have := congrArg (Nat.cast (R := ℝ)) f.finrank_range_add_finrank_ker
  simp only [cod, Nat.cast_add, finrank_fintype_fun_eq_card] at *; linarith
theorem cod_comap (f : (σ → k) →ₗ[k] τ → k) (U : Submodule k (τ → k)) : cod (U.comap f) ≤ cod U := by
  rw [← U.ker_mkQ, ← LinearMap.ker_comp, cod_ker, cod_ker]
  exact Nat.cast_le.2 (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
theorem cod_iInf [Fintype J] (U : J → Submodule k (σ → k)) : cod (⨅ q, U q) ≤ ∑ q, cod (U q) := by
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp [cod_top]
  | insert a s h i => rw [Finset.inf_insert, Finset.sum_insert h]; linarith [cod_inf (U a) (s.inf U)]
theorem rank_le_cod {θ : Matrix τ σ k} {U : Submodule k (σ → k)} {U' : Submodule k (τ → k)} (h : ∀ x ∈ U, θ *ᵥ x ∈ U') :
    (θ.rank : ℝ) ≤ cod U + finrank k U' := by
  have a := cod_anti (U := U ⊓ LinearMap.ker θ.mulVecLin) inf_le_right
  have c := congrArg (Nat.cast (R := ℝ)) (θ.mulVecLin.domRestrict U).finrank_range_add_finrank_ker
  have d : finrank k (LinearMap.range (θ.mulVecLin.domRestrict U)) ≤ finrank k U' := Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact h _ x.2)
  have e : finrank k (LinearMap.ker (θ.mulVecLin.domRestrict U)) = finrank k (U ⊓ LinearMap.ker θ.mulVecLin :) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict]
  rw [cod_ker] at a
  have := (Nat.cast_le (α := ℝ)).2 d
  simp only [cod, e, Nat.cast_add, Matrix.rank] at *; linarith
def zc (k : Type) [Field k] (B : σ → Prop) : Submodule k (σ → k) := LinearMap.ker (LinearMap.funLeft k k (Subtype.val : {a // B a} → σ))
theorem mem_zeroCoordinates_iff {B : σ → Prop} {x : σ → k} : x ∈ zc k B ↔ ∀ a, B a → x a = 0 := ⟨fun h a b => congrFun h ⟨a, b⟩, fun h => funext fun a => h a a.2⟩
theorem codim_zeroCoordinates_le_card (B : σ → Prop) : cod (zc k B) ≤ card {a // B a} := by
  rw [zc, cod_ker, ← finrank_fintype_fun_eq_card k]; exact Nat.cast_le.2 (Submodule.finrank_le _)
def IsSmallSubspace (w : ℝ) (W : Submodule K E) : Prop := W.FG ∧ finrank K W ≤ w
variable {w w' : ℝ} {W W' : Submodule K E}
end
variable {V k : Type} [Field k]
variable [Fintype V] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Option V → ℕ} {n : ℕ}
def bv (s : Option V → ℕ) : ℝ := (∏ v, s (some v) : ℕ)
end JetModuleSystems.S
