import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.TestFunctions
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Defs

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles ComplexConjugate Analysis Analysis.Standard
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical

variable [Rank] {S : Finset (Place F)} {Φ : AdelicMatrices → ℂ} {φ φ' : AdelicMatricesˣ → ℂ} {α α' : Place F → Fin n → ℂ}

theorem norm_eq_one {v : Place F} {a : v.adicCompletion F} (l : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  rw [← sub_add_cancel a 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (l.ne.trans_eq norm_one.symm), norm_one, max_eq_right l.le]

def conductor : ℕ := (Automorphic.Tate.exists_conductor F).choose

theorem conductor_ne_zero : conductor ≠ 0 := (Automorphic.Tate.exists_conductor F).choose_spec.1

structure IsLevel (S : Finset (Place F)) (P Q : ℕ) : Prop where
  one : 1 < Q
  eq : 2 * conductor * Q = P
  small : ∀ v ∈ S, ‖(Q : v.adicCompletion F)‖ < 1
  coprime : ∀ v ∉ S, (pnorm v).Coprime P
  different : ∀ v ∉ S, ‖ev v (Automorphic.Tate.different F).1‖ = 1

abbrev deep (S) (P : ℕ) := test S P (2 / P ^ 2)

namespace IsLevel
variable {P Q : ℕ} (l : IsLevel S P Q) {γ : Inf → ℂ} {ξ : AdelicMatrices}
include l

theorem ne_zero : P ≠ 0 := l.eq ▸ mul_ne_zero (mul_ne_zero two_ne_zero conductor_ne_zero) l.one.ne_bot

theorem dvd : Q ∣ P := Dvd.intro_left _ l.eq

theorem units {z : Idele F} (a : ∀ v ∉ S, ‖ev v z.1‖ = 1) (b : z.1 - 1 ∈ multiples F Q) : (∀ v, ‖ev v z.1‖ = 1) ∧ z.1 - 1 ∈ multiples F Q :=
  ⟨fun v => (em (v ∈ S)).elim (fun s => norm_eq_one (by simpa only [map_sub, map_one] using (b v).trans_lt (l.small v s))) (a v), b⟩

theorem unit (v) (s : v ∉ S) : ‖algebraMap F (v.adicCompletion F) (2 / P ^ 2)‖ = 1 := by
  rw [map_div₀, map_pow, map_natCast, map_ofNat, norm_div, norm_pow, norm_nat_eq_one.2 (l.coprime v s), one_pow, div_one]
  exact_mod_cast norm_nat_eq_one.2 ((l.coprime v s).coprime_dvd_right (n := 2) ⟨_, l.eq ▸ mul_assoc ..⟩)

theorem divides (h : ξ ∈ lattice S P) : Divides P ξ := fun i j v => (em (v ∈ S)).elim (h.2 v · i j) fun s =>
  (mem_whole.1 (mem_order.1 h.1 v s) i j).trans (norm_nat_eq_one.2 (l.coprime v s)).ge

theorem near (z : deep S P γ ξ ≠ 0) : ξ.det - 1 ∈ multiples F Q := multiples_le l.dvd (taylor l.ne_zero (l.divides (mem_of_test z))).1

theorem far (z : transform (deep S P γ) ξ ≠ 0) : algebraMap F _ (P ^ 2 / 2) ^ n * ξ.det - 1 ∈ multiples F Q := by
  rw [transform_test] at z
  have k (i j) : conductor * (P * (ξ - withArch 0 (algebraMap F (Adele F) (2 / P ^ 2)) • (1 : AdelicMatrices)) i j) ∈ integral F := by
    refine (Automorphic.Tate.exists_conductor F).choose_spec.2 _ fun u o => .trans (congrArg psi ?_)
      (psi_period (y := .single j i (u * P)) (base_add (Divides.mem fun a b => ?_) (funext fun p => ?_)) (left_ne_zero_of_mul z))
    · rw [Matrix.trace_single_mul, smul_eq_mul, mul_assoc]
    · rw [Matrix.single_apply]; split
      exacts [fun v => by grw [map_mul, norm_mul, o.2 v, one_mul, map_natCast], zero_mem _]
    · rw [infinite_apply, Matrix.single_apply]; split <;> simp [norm_le_zero_iff.1 o.1]
  suffices _ by simpa only [Matrix.det_smul, Fintype.card_fin] using (taylor (x := algebraMap F (Adele F) (P ^ 2 / 2) • ξ) l.one.ne_bot this).1
  refine fun i j v => le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (k i j v))
  rw [← norm_mul]; refine (congrArg norm ?_).le
  simp only [map_sub, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ev_withArch, ev_algebraMap, map_div₀, map_pow, map_natCast, map_ofNat, ← l.eq]
  have : (Q : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 l.one.ne_bot
  have := conductor_ne_zero
  push_cast; field_simp

theorem balanced (s : ∃ g : SchwartzMap Inf ℂ, ∀ u, γ u = g u) : IsBalanced (deep S P γ) := by
  have zero : 0 - 1 ∉ multiples F Q := fun k => by
    have := Fact.mk l.one
    simpa using norm_congr (Ideal.mem_span_singleton.2 (exists_nat_mul (F := F) (a := 0 - 1) l.one.ne_bot (by simpa using k)))
  exact ⟨isBruhat_test l.ne_zero s, fun x e => not_not.1 fun z => zero (e ▸ l.near z), fun x e => not_not.1 fun z => zero (by simpa only [e, mul_zero] using l.far z)⟩

theorem exists_far : ∃ a : Fˣ, ∀ γ, ∀ g ∈ core S, transform (deep S P γ) g ≠ 0 → (∀ v, ‖ev v (diag a * det g).1‖ = 1) ∧ (diag a * det g).1 - 1 ∈ multiples F Q := by
  refine ⟨.mk0 ((P : F) ^ 2 / 2) (by simpa using l.ne_zero) ^ n, fun γ g o z => l.units (fun v s => ?_) ?_⟩ <;>
    rw [Units.val_mul, map_pow, Units.val_pow_eq_pow_val, diag_val, val_det, Units.val_mk0]
  · rw [map_mul, norm_mul, norm_core o s, map_pow, norm_pow, ev_algebraMap, ← inv_div, map_inv₀, norm_inv, l.unit v s]; simp
  · exact l.far z

end IsLevel

end SteinbergForms.Actual.Linear
