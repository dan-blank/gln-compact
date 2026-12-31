import Mathlib
import AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.SinglePoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FrobeniusBasePointsAndChords : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ (j : Fin (0 + 1)) (w : ℂ_[l]), w ≠ 0 → ‖w‖ < 1 →
  ∃ (p₀ p₁ p₀' p₁' : Pt E.la.1) (x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' : ℂ_[l]), HasAffineCoordinates₂ p₀ x₀ y₀ ∧ HasAffineCoordinates₂ p₁ x₁ y₁ ∧ HasAffineCoordinates₂ p₀' x₀' y₀' ∧ HasAffineCoordinates₂ p₁' x₁' y₁' ∧
    IsAwayFromConstantTerms S x' e x₀ ∧ IsAwayFromConstantTerms S x' e x₀' ∧ ‖y₀‖ = 1 ∧ ‖y₀'‖ = 1 ∧ ‖x₁ - x₀‖ < 1 ∧ ‖y₁ - y₀‖ < 1 ∧ ‖x₁' - x₀'‖ < 1 ∧ ‖y₁' - y₀'‖ < 1 ∧
    p₁ - p₀ - E.γ (E.C.toCe.cl (E.C.pt j w)) ∈ NearOriginSubgroup E.la.1 ρ ∧ p₁' - p₀' - E.γ (E.C.toCe.cl (E.C.pt j (w ^ l ^ (2 * f)))) ∈ NearOriginSubgroup E.la.1 ρ ∧
    ‖x₀' - x₀ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖y₀' - y₀ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖x₁' - x₁ ^ l ^ (2 * f)‖ ≤ ρ ∧ ‖y₁' - y₁ ^ l ^ (2 * f)‖ ≤ ρ

def ChordUnitPowerTransport : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ (x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' : ℂ_[l]), IsAwayFromConstantTerms S x' e x₀ → IsAwayFromConstantTerms S x' e x₀' → ‖y₀‖ = 1 → ‖y₀'‖ = 1 →
    ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → ‖x₁' - x₀'‖ < 1 → ‖y₁' - y₀'‖ < 1 →
    ‖x₀' - x₀ ^ l ^ (2 * f)‖ ≤ ρ → ‖y₀' - y₀ ^ l ^ (2 * f)‖ ≤ ρ → ‖x₁' - x₁ ^ l ^ (2 * f)‖ ≤ ρ → ‖y₁' - y₁ ^ l ^ (2 * f)‖ ≤ ρ →
    U1 (ep S x' y' x₀ y₀ x₁ y₁) ∧ U1 (ep S x' y' x₀' y₀' x₁' y₁') ∧
      HasPowerCoefficients S.C (l ^ (2 * f)) ρ (ep S x' y' x₀ y₀ x₁ y₁) (ep S x' y' x₀' y₀' x₁' y₁')

theorem nearOriginSubgroup_mono₂ {S : Type} [NormedField S] (a : S) {δ δ' : ℝ} (h : δ ≤ δ') : NearOriginSubgroup a δ ≤ NearOriginSubgroup a δ' :=
  AddSubgroup.closure_mono fun _ hp x y hc => ⟨(hp x y hc).1, (hp x y hc).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

theorem laurent_discPoint_zero {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) : L.pt j 0 = 1 := by
  unfold Lr.pt
  have hc := laurent_coeff_of L _ (exists_laurent_coeff_eq_single L j 0)
  have h0 : ‖L.of (Pi.single j (Pi.single (-1 : ℤ) (0 : S)))‖ ≤ 0 :=
    (L.nr _ 0 le_rfl).2 fun j' i => by rw [hc]; exact (norm_single_single_neg_one_le₂ j j' 0 i).trans (by simp)
  rw [norm_le_zero_iff.1 h0, sub_zero]

theorem hasPowerCoefficients_inv {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) (m : ℕ) {δ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ δ) {a a' b b' : K} (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (hab : a * b = 1) (hab' : a' * b' = 1) (h : HasPowerCoefficients C (l ^ m) δ a a') : HasPowerCoefficients C (l ^ m) δ b b' := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hl
  have hq : 0 < l ^ m := pow_pos (Fact.out : l.Prime).pos _
  have bd : ∀ x : K, ‖x‖ ≤ 1 → ∀ j i, ‖C.co x j i‖ ≤ 1 := fun x hx => (C.nr x 1 zero_le_one).1 hx
  obtain ⟨b'', hb''⟩ : ∃ x, C.co x = fun j i => C.co b j i ^ l ^ m := by
    refine (C.rg _).2 ⟨⟨1, fun j i => ?_⟩, fun j => ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (bd b hb j i)
    · have := ((C.rg (C.co b)).1 ⟨_, rfl⟩).2 j
      simpa [zero_pow hq.ne'] using this.pow (l ^ m)
  have hT0 : HasPowerCoefficients C (l ^ m) δ b b'' := fun j i => by rw [hb'']; simp [hδ0]
  have hn'' : ‖b''‖ ≤ 1 := (C.nr _ 1 zero_le_one).2 fun j i => by
    rw [hb'', norm_pow]; exact pow_le_one₀ (norm_nonneg _) (bd b hb j i)
  have hab1 : ‖a' * b'' - 1‖ ≤ δ := by
    have hT := hasPowerCoefficients_mul C m hl ha hb ha' h hT0
    rw [hab] at hT
    refine (C.nr _ δ hδ0).2 fun j i => ?_
    have e1 := hT j i
    rw [laurent_coeff_one₃] at e1
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, laurent_coeff_one₃]
    split_ifs at e1 ⊢ <;> simpa [zero_pow hq.ne'] using e1
  have hdiff : ‖b'' - b'‖ ≤ δ := by
    have hba : b' * a' = 1 := by rw [mul_comm]; exact hab'
    have e : b'' - b' = b' * (a' * b'' - 1) := by
      calc b'' - b' = (b' * a') * b'' - b' := by rw [hba, one_mul]
        _ = _ := by ring
    rw [e]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb').trans hab1)
  intro j i
  have h5 := (C.nr _ δ hδ0).1 (by rw [norm_sub_rev]; exact hdiff) j i
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, hb''] at h5
  exact h5

end PadicSections.G.LocalCurveModels
