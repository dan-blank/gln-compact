import GaussianModel.Corollaries.FunctionalEquation.AnalyticContinuation
import GaussianModel.Foundations.Theta.Rational

noncomputable section

namespace ModelCorollaries.Statement.Equation

open Filter Topology Complex ComplexConjugate
open GaussianFoundations.Ideles (Place pnorm)
open AutomorphicGLn.Statement (ResidueFieldSize Forms RationalCuspForms IsImaginaryQuadratic powerSums size)
open AutomorphicGLn.Converse.Automorphy (recip eventually_codiscrete)

variable {E : Type} [Field E] [NumberField E] {α α' β : Place E → Multiset ℂ} {s : ℂ}

def Completes (α : Place E → Multiset ℂ) : Prop := ∃ N β μ q ξ, (∀ᶠ v in cofinite, β v = α v) ∧ IsCompleted N β μ q ξ ∧
  ∀ s : ℂ, 2 < s.re → Multipliable fun v => factor v (β v) s

theorem Completes.congr (e : ∀ᶠ v in cofinite, α v = α' v) : Completes α → Completes α' :=
  fun ⟨_, _, _, _, _, k, c⟩ => ⟨_, _, _, _, _, EventuallyEq.trans k e, c⟩

theorem factor_add (v : Place E) (a b s) : factor v (a + b) s = factor v a s * factor v b s := by simp only [factor, Multiset.map_add, Multiset.prod_add]

theorem Completes.add : Completes α → Completes α' → Completes fun v => α v + α' v := by
  rintro ⟨N, β, μ, q, ξ, e, c, m⟩ ⟨N', β', μ', q', ξ', e', c', m'⟩
  obtain ⟨ε, k⟩ := c.equation
  obtain ⟨ε', k'⟩ := c'.equation
  refine ⟨N + N', β + β', μ + μ', q * q', ξ * ξ', EventuallyEq.add e e', ⟨by simp [c.card_β, c'.card_β], by simp [c.card_μ, c'.card_μ, mul_add],
    mul_pos c.pos c'.pos, fun s l => ?_, c.meromorphic.mul c'.meromorphic, ε * ε', (k.fun_mul k').mono fun s e => e.trans (by simp only [Pi.mul_apply, map_mul]; ring)⟩,
    fun s l => ((m s l).mul (m' s l)).congr fun v => (factor_add ..).symm⟩
  simp only [Pi.mul_apply, Pi.add_apply, c.eq s l, c'.eq s l, factor_add, (m s l).tprod_mul (m' s l), Multiset.map_add, Multiset.prod_add, Nat.cast_mul,
    natCast_mul_natCast_cpow]
  ring

theorem Completes.twist (t : ℝ) : Completes α → Completes fun v => (α v).map (· * (pnorm v : ℂ) ^ (-(t * I))) := by
  rintro ⟨N, β, μ, q, ξ, e, c, m⟩
  obtain ⟨ε, k⟩ := c.equation
  have shift (v : Place E) s : factor v ((β v).map (· * (pnorm v : ℂ) ^ (-(t * I)))) s = factor v (β v) (s + t * I) := by
    simp only [factor, Multiset.map_map, Function.comp_def, neg_add_rev, cpow_add _ _ (pnorm_ne v), mul_assoc]
  have pos : (q : ℂ) ≠ 0 := mod_cast c.pos.ne'
  obtain ⟨a, ne, move⟩ : ∃ a ≠ 0, ∀ s : ℂ, (q : ℂ) ^ ((s + t * I) / 2) = a * q ^ (s / 2) :=
    ⟨q ^ (t * I / 2), by simp [c.pos.ne'], fun s => by rw [add_comm, add_div, cpow_add _ _ pos]⟩
  refine ⟨N, fun v => (β v).map (· * (pnorm v : ℂ) ^ (-(t * I))), μ.map (t * I + ·), q, fun s => a⁻¹ * ξ (s + t * I), e.mono fun v => congrArg _,
    ⟨by simp [c.card_β], by simp [c.card_μ], c.pos, fun s l => ?_,
      fun s => (MeromorphicAt.const _ s).mul (AutomorphicGLn.Converse.Automorphy.meromorphic_comp c.meromorphic (g := (· + t * I)) (by fun_prop) s),
      ε * conj a / a, eventually_codiscrete.2 fun s => ?_⟩, fun s l => by simpa only [shift] using m _ (by simpa)⟩
  · simp only [c.eq (s + t * I) (by simpa), shift, move, Multiset.map_map, Function.comp_def, add_assoc, mul_assoc, inv_mul_cancel_left₀ ne]
  filter_upwards [(AutomorphicGLn.Converse.Automorphy.tendsto_punctured (g := (· + t * I)) (by fun_prop) (add_left_injective _) s).eventually
    (eventually_codiscrete.1 k _)] with z e
  have : conj a ≠ 0 := by simpa
  rw [e, show 1 - conj (z + t * I) = 1 - conj z + t * I by simp; ring, map_mul, map_inv₀]
  field_simp

variable {F : Forms E} (P : F.ImaginaryQuadraticCuspFormHypotheses)
include P

end ModelCorollaries.Statement.Equation
