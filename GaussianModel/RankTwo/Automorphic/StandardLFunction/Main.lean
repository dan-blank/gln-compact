import GaussianModel.RankTwo.Automorphic.StandardLFunction.FunctionalEquation
import GaussianModel.RankTwo.Automorphic.StandardLFunction.RamifiedCharacter
import GaussianModel.RankTwo.Automorphic.StandardLFunction.FiniteEquations
import GaussianModel.RankTwo.Automorphic.RankinSelberg.IdelicCharacters

noncomputable section
namespace Automorphic.Standard
open NumberField GaussianFoundations.Ideles Rankin
open GaussianFoundations.HeckeCharacters₂ (pull pull_diag)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {ψ : Hecke F} {𝔮 : Place F} {B : ℝ}

theorem exists_type (χ : Class F →ₜ* Circle) : ∃ μ, HasType χ μ := by
  choose t n e using fun w => GaussianFoundations.HeckeCharacters₂.exists_archimedeanCharacter₂ ((pull χ).comp ⟨atInf w, continuous_atInf w⟩)
  exact (exists_hasType_of_atInf_eq fun w u => congr($(e w) u)).imp fun _ => And.left

namespace Twist
variable (X : Twist f)

theorem moment [HasSaving] : Moment (euler X.roots) 2 := (HasSaving.second f X.out).mono fun 𝔫 n => by simp [← X.coeff_euler n, coeff]

theorem sums [HasSaving] : Twists.Sums (euler X.roots) X.L := fun s l => (X.moment.summable one_le_two l).hasSum_iff.2 <| by
  obtain ⟨σ, a, b⟩ := exists_between l
  exact eqOn_of_far (Complex.differentiableOn_tsum_of_summable_norm (X.moment.summable one_le_two (s := σ) a).norm
    (fun 𝔫 => by simpa only [Complex.cpow_neg, div_eq_mul_inv] using (differentiableOn_neg {s : ℂ | σ < s.re} |>.const_cpow (c := 𝔫.absNorm)
      (.inr fun s m => neg_ne_zero.2 (Complex.ne_zero_of_one_lt_re (a.trans m)))).const_mul (euler X.roots 𝔫))
    (isOpen_lt continuous_const Complex.continuous_re) fun _ _ m => norm_div_le _ _ (one_pos.trans a) (le_of_lt m)) X.entire.differentiableOn (le_max_left σ _)
    (fun _ l => (X.hasSum_roots (max_lt_iff.1 l).2).tsum_eq) b

theorem Deep.exists_hecke {X : Twist f} (d : X.Deep) : ∃ ψ : Hecke F, ∀ v : Place F, ψ.χ v.asIdeal = X.value v := by
  obtain ⟨ψ, e, un⟩ := GaussianFoundations.HeckeCharacters₂.exists_hecke (pull X.χ) (pull_diag _)
  refine ⟨ψ, fun v => ?_⟩
  have unit (u : (v.adicCompletion F)ˣ) : Valued.v u.1 = 1 ↔ ‖u.1‖ = 1 :=
    ⟨norm_eq_zpow (n := 0), fun e => by simp [GaussianFoundations.HeckeCharacters₂.valued_eq, GaussianFoundations.HeckeCharacters₂.ord_eq_zero e]⟩
  replace un := un v
  simp only [unit, value] at un ⊢
  split_ifs with m
  · obtain ⟨-, u, e, -, n⟩ := d v m
    exact ψ.eq_zero _ fun c => n (un.2 c u e)
  exact (e v (.mk0 _ _) (un.1 fun u e => X.kills (near_atFin e ((norm_sub_le_max ..).trans (by simp [e, X.one m]))))
    (((valued_algebraMap v _).trans (v.valuation_of_algebraMap _)).trans (intValuation_uniformiser v))).symm

def mul (ψ : Hecke F) : Twist f :=
  have e (v) := absAt_mul (v := v) X.ne ψ.ne_bot
  have l (v) := (e v).trans_le (mul_le_of_le_one_right (absAt_pos ..).le (absAt_le_one ..))
  ⟨X.𝔠 * ψ.𝔪, mul_ne_zero X.ne ψ.ne_bot, fun v => (l v).trans (X.le v), X.χ * idelic ψ, fun {u} h => by
    simp [X.kills ⟨h.1, fun v => (h.2 v).imp_right (l v).trans'⟩, arch_eq_one_iff.1 h.1, idelic_of_congr ψ (fun v => (h.2 v).1)
      fun v => (h.2 v).2.trans ((e v).trans_le (mul_le_of_le_one_left (absAt_pos ..).le (absAt_le_one ..)))]⟩

theorem mul_apply (c) : (X.mul ψ).χ c = X.χ c * idelic ψ c := rfl
end Twist

end Automorphic.Standard
