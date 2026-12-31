import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.LFunctions.HeckeCharacters.ThetaIntegral
import Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ} {p : Finset (RealInfinitePlace₂ k)} {t : RealInfinitePlace₂ k → ℝ}
structure IsUnitaryHeckeOfInfinityType (ω : IdeleGroup₄ k →* ℂˣ) (p : Finset (RealInfinitePlace₂ k)) (t : RealInfinitePlace₂ k → ℝ) : Prop where
  cont : Continuous ω
  triv : ∀ u, ω (principalIdele₄ k u) = 1
  un : ∀ a, ‖(ω a : ℂ)‖ = 1
  sum : ∑ w, t w = 0
  split : ∀ a, (ω a : ℂ) = (∏ w ∈ p, (SignType.sign (a.1.1 w : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (∑ w, t w * Real.log |(a.1.1 w : ℝ)| : ℝ)) * wf ω a
lemma sg2 (p : Finset (RealInfinitePlace₂ k)) (a : IdeleGroup₄ k) : (∏ w ∈ p, (SignType.sign (a.1.1 w : ℝ) : ℂ)) *
    (∏ w ∈ p, (SignType.sign (a.1.1 w : ℝ) : ℂ)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  rcases (a.1.1 w).ne_zero.lt_or_gt with l | l
  · simp [sign_neg l]
  · simp [sign_pos l]
variable (h : IsUnitaryHeckeOfInfinityType ω p t)
include h
lemma IsUnitaryHeckeOfInfinityType.inv : IsUnitaryHeckeOfInfinityType ω⁻¹ p (-t) := ⟨h.cont.inv, by simp [h.triv], by simp [h.un], by simp [h.sum], fun a => by
  rw [wf_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h.split, mul_inv, mul_inv, ← Complex.exp_neg,
    ← eq_inv_of_mul_eq_one_left (sg2 p a)]
  simp⟩
end LocalCoefficients.GlobalHeckeLFunctions
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ} {p : Finset (RealInfinitePlace₂ k)} {τ : RealInfinitePlace₂ k → ℝ}
lemma id_thm {f g : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (x : ℝ) (h : ∀ s : ℂ, x < s.re → f s = g s) :
    f = g := (df.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
  (dg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := (x + 1 : ℝ)) (by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show x < ((x + 1 : ℝ) : ℂ).re by simp)] with s hs using h s hs)
end LocalCoefficients.GlobalHeckeLFunctions
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
lemma hasProd_eulerFactor_Lf {K : Type} [Field K] [NumberField K] {c : ClassFieldsTheory.Pl K → ℂ} {s : ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (fun v => (1 - eulerFactorTerm c s v)⁻¹) (EulerProductLFunction c s) := by
  have hl := (sumL K c s hc hs).of_norm
  rw [funext lt_eq] at hl
  have lt : ∀ p, ‖eulerFactorTerm c s p‖ < 1 := fun p => (norm_eulerTerm_le_half₂ hc hs p).trans_lt (by norm_num)
  have ne : ∀ p, 1 - eulerFactorTerm c s p ≠ 0 := fun p e => by have := lt p; rw [← sub_eq_zero.1 e] at this; simp at this
  have a : ∀ p, HasSum (fun n : ℕ => eulerFactorTerm c s p ^ (n + 1) / (n + 1)) (-Complex.log (1 - eulerFactorTerm c s p)) := fun p => by
    have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log (lt p))
    simpa using this
  have b := (hl.hasSum.prod_fiberwise a).cexp
  rw [EulerProductLFunction, funext lt_eq]
  refine b.congr_fun fun v => ?_
  simp only [Function.comp, Complex.exp_neg, Complex.exp_log (ne _)]
lemma eps_tate {x : Pt} {ψ} {ω : x.Kˣ →* ℂˣ} (h : Continuous ω) (g : GoodPsi x ψ) (s : ℂ) :
    epsPsi x ψ (parameterOfQuasicharacter x ω) s = tate x (ω * E.om x s) ψ (sd x ψ) := by
  rw [LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 h g, E.tate_mul_normQuasicharacter, AutomorphicRepresentationsGL.Lc.zpow_cpow (q_pos x), residueCard_cast_eq, ← Complex.cpow_int_mul]
  congr 2; push_cast; ring
lemma om_coe_eq_q_cpow_neg_od_mul (x : Pt) (s a) : (E.om x s a : ℂ) = (x.q : ℂ) ^ (-(od a : ℂ) * s) := rfl
lemma om_mul_om (x : Pt) (a b : ℂ) : E.om x a * E.om x b = E.om x (b + a) := by
  ext u; simp only [MonoidHom.mul_apply, Units.val_mul, om_coe_eq_q_cpow_neg_od_mul]
  rw [← cpow_add _ _ (q_ne x)]; congr 1; ring
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {ω : IdeleGroup₄ K.K →* ℂˣ} {p : Finset (RealInfinitePlace₂ K.K)} {τ : RealInfinitePlace₂ K.K → ℝ}
instance : IsTotallyReal K.K := K.tr
def ReD (μ : AutomorphicRepresentationsGL.Hecke K.K) (e : RealInfinitePlace₂ K.K → Bool) (t : RealInfinitePlace₂ K.K → ℝ) : Prop :=
  ∀ w (y : ℝˣ), (μ.re w y : ℂ) = AutomorphicRepresentationsGL.chR (e w).toNat ((0 : ℝ) + t w * I) y
def IsUnitaryHeckeCharacter₈ (μ : AutomorphicRepresentationsGL.Hecke K.K) : Prop := ∀ x, ‖(μ.χ x : ℂ)‖ = 1
lemma ReD.mul {μ μ' : AutomorphicRepresentationsGL.Hecke K.K} {e t e' t'} (h : ReD μ e t) (h' : ReD μ' e' t') :
    ReD (μ.hmul μ') (fun w => xor (e w) (e' w)) (t + t') := fun w y => by
  rw [show ((μ.hmul μ').re w y : ℂ) = μ.re w y * μ'.re w y from rfl, h, h', AutomorphicRepresentationsGL.Loc.chR_mul _ _ _ _ y.ne_zero]
  refine AutomorphicRepresentationsGL.Loc.realChar_congr_mod_two (by beta_reduce; cases e w <;> cases e' w <;> rfl) (by simp; ring) y.ne_zero
def hinv (μ : AutomorphicRepresentationsGL.Hecke K.K) : AutomorphicRepresentationsGL.Hecke K.K := ⟨μ.χ⁻¹, μ.cont.inv, fun a => by simp [μ.triv]⟩
lemma ReD.inv {μ : AutomorphicRepresentationsGL.Hecke K.K} {e t} (h : ReD μ e t) : ReD (hinv μ) e (-t) := fun w y => by
  rw [show (hinv μ).re w y = (μ.re w y)⁻¹ from rfl, ← map_inv, h, Units.val_inv_eq_inv_val, AutomorphicRepresentationsGL.Loc.realChar_inv _ _ y.ne_zero]
  simp
end LocalCoefficients.GlobalHeckeLFunctions
end
end
