import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Statement
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Homogeneity

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex units)
open MvPolynomial (X rename)
open Real (exp exp_pos)
variable {P Y : Type} {T : Sheaves Y} {z Q C V u υ υ' : Y → ℝ} {f g : ℕ → T.Ob → ℝ} {χ : T.Ob → ℝ} {ζ ξ ζ' ξ' : ℕ → Tests.Poly Y} {a a' e : ℝ}

variable (T z Q C V υ ζ ξ a e) in
structure Corrects : Prop where
  nonneg : 0 ≤ a ∧ 0 ≤ e
  norms : ∀ᶠ j in atTop, NormOn T (fun _ => True) (ζ j) a ∧ NormNear T Q Q (ξ j) a ∧ NormNear T Q C (ξ j) (a * e) ∧ NormNear T Q (C ⊓ (V - z - υ) ⊓ (υ - z)) (ζ j) (a * e)
  zero : ∀ ε > 0, ∀ᶠ j in atTop, NormNear T Q (Q ⊓ ((3 : ℝ) • z - υ) ⊓ (υ - z)) (ζ j + ξ j) ε

variable (T z Q C V f g a e) in
structure Glues (U : Set (Y → ℝ)) : Prop where
  norms : ∀ᶠ j in atTop, T.IsTest (fun _ => True) a (f j) ∧ T.IsTest (T.LiesOn Q) a (g j) ∧ T.IsTest (T.LiesOn C) (a * e) (g j - f j) ∧
    ∀ υ ∈ U, T.IsTest (T.LiesOn (C ⊓ (V - z - υ) ⊓ (υ - z))) (a * e) (f j)
  zero : ∀ υ ∈ U, ∀ M, T.LiesOn (Q ⊓ ((3 : ℝ) • z - υ) ⊓ (υ - z)) M → Tendsto (g · M) atTop (𝓝 0)

theorem isTest_of_normOn {θ c} (h : NormOn T (fun _ => True) θ a) (p : 0 ≤ a) (t : T.IsTest (fun _ => True) c χ) : T.IsTest (fun _ => True) (a * c) (T.op θ χ) :=
  ⟨thick_top.additive_op t.1 θ, mul_nonneg p t.2, fun m => h t m⟩

namespace Corrects
variable (h : Corrects T z Q C V υ ζ ξ a e)
include h

theorem tendsto {c} (k : ∀ᶠ j in atTop, (∃ c, T.IsTest (fun _ => True) c (f j)) ∧ T.IsTest (T.LiesOn Q) c (f j)) (M) (on : T.LiesOn (Q ⊓ ((3 : ℝ) • z - υ) ⊓ (υ - z)) M) :
    Tendsto (fun j => T.op (ζ j + ξ j) (f j) M) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε p =>
  let ⟨δ, q, lt⟩ := exists_pos_mul_lt p (c * T.mass M)
  ((h.zero δ q).and k).mono fun _ h => by rw [Real.dist_0_eq_abs]; linarith [(h.1 h.2.1.choose_spec h.2.2).le on]

theorem single (t : T.IsTest (fun _ => True) 1 χ) : Glues T z Q C V (fun j => T.op (ζ j) χ) (fun j => T.op (ζ j + ξ j) χ) (2 * a) e {υ} := by
  obtain ⟨pa, pe⟩ := h.nonneg
  have n : T.IsTest (T.LiesOn Q) 1 χ := t.mono (by simp)
  refine ⟨h.norms.mono fun j ⟨w, x, y, z⟩ => ?_, by rintro _ rfl; exact h.tendsto (.of_forall fun _ => ⟨⟨_, t⟩, n⟩)⟩
  replace w := isTest_of_normOn w pa t
  simp only [map_add, LinearMap.add_apply, add_sub_cancel_left, Set.mem_singleton_iff, forall_eq]
  exact ⟨w.of_le (by linarith), ((w.mono (by simp)).add (x t n)).of_le (by linarith), (y t n).of_le (by nlinarith), (z t n).of_le (by nlinarith)⟩

theorem square (k : Corrects T z Q C V υ' ζ' ξ' a' e) (t : T.IsTest (fun _ => True) 1 χ) :
    Glues T z Q C V (fun j => T.op (ζ j * ζ' j) χ) (fun j => T.op ((ζ j + ξ j) * (ζ' j + ξ' j)) χ) (4 * (a * a')) e {υ, υ'} := by
  obtain ⟨pa, pe⟩ := h.nonneg
  have p := mul_nonneg pa k.nonneg.1; have := mul_nonneg p pe
  refine ⟨?_, ?_⟩
  · filter_upwards [h.norms, k.norms, (k.single t).norms] with j ⟨w, x, y, z⟩ ⟨w', x', y', z'⟩ ⟨_, n, _⟩
    obtain ⟨_, s⟩ := thick_top.exists_op t (ζ' j + ξ' j)
    have one := isTest_of_normOn w pa t; have two := isTest_of_normOn w' k.nonneg.1 t; have both := isTest_of_normOn w pa two
    have n₁ : T.IsTest (T.LiesOn Q) _ _ := one.mono (by simp)
    have mul a b : T.op (a * b) χ = T.op a (T.op b χ) := by rw [map_mul]; rfl
    rw [show (ζ j + ξ j) * (ζ' j + ξ' j) = ζ j * ζ' j + (ξ j * (ζ' j + ξ' j) + ξ' j * ζ j) by ring, map_add, LinearMap.add_apply, add_sub_cancel_left, map_add _ (_ * _),
      LinearMap.add_apply, mul, mul, mul]
    refine ⟨both.of_le (by linarith), ((both.mono (by simp)).add ((x s n).add (x' one n₁))).of_le (by linarith), ((y s n).add (y' one n₁)).of_le (by linarith), ?_⟩
    rintro _ (rfl | rfl)
    · exact (z two (two.mono (by simp))).of_le (by linarith)
    rw [← mul, mul_comm (ζ j), mul]; exact (z' one n₁).of_le (by linarith)
  rintro _ (rfl | rfl)
  · simp only [map_mul]; exact h.tendsto ((k.single t).norms.mono fun _ h => ⟨thick_top.exists_op t _, h.2.1⟩)
  simp only [mul_comm (ζ _ + _), map_mul]; exact k.tendsto ((h.single t).norms.mono fun _ h => ⟨thick_top.exists_op t _, h.2.1⟩)

end Corrects

variable [Divisors P] [Divisors Y]

end FormsAsCovers.Summit.Exact
