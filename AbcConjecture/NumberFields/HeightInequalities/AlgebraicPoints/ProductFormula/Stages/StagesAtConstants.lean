import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.Stages.LiftedRelations
import AbcConjecture.NumberFields.Vojta.RationalFunctions.Houses
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.ExtendedPoint
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.FormOfRelation
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.EvaluationSpecialisation
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.DenominatorZerothComponent

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.StagesAtConstants
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.V.Rational (specialize Killable HasForm houseLaws)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded Good)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate (SpecializeBoundWith)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate.StagesWithOfParts (DegreeMonomials)
open AbcNumberFields.Extra.Vojta.Stages (formOfRelation evalSpecialize denBarNeZero)
open AbcNumberFields.Extra.Vojta.Stages.ExtendedPoint (logHouse_one_eq_zero logHouse_natCast_eq logHouse_pow_le₄ logHouse_monomial_le logHouse_det_le)
open Fintype (card)
open AbcNumberFields.DegreeFree.Homog.Balance.Pick (logNorm_mul logNorm_le_logarithmic_house)
open AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.LiftedRelations (liftedRel specialize_liftedRel bounded_liftedRel map_specialize
  logNorm_natCast coeff_zero_ne_zero_of_isUnit)

def AlgebraAt (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (Witt p)) (num : β → MvPolynomial α (Witt p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : Extended α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → Killable p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : Extended α β μ → Witt p,
      KillsAt p n 3 k' x (extendedRel den num e E mon) (stagePlace u) (stageExponent a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def CalcAt (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), scaleLoss (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lh ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* Witt p), IsUnit (σ M) ∧ k < p ∧
      KillsAt p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem last_stage_le {c a' Γ s L J r₀ ε W g ι : ℝ} (hJ : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (hsW : s ≤ W) (ha' : 0 ≤ a') (hΓ0 : 0 ≤ Γ) (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ hJ]; linarith
  have e3 : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have e4 : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have e5 := mul_le_mul_of_nonneg_left e2 hΓ0
  have e6 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.StagesAtConstants
