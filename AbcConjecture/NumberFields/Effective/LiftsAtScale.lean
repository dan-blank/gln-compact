module

public import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Statement
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Chain.Part02
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.LiftsT
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.WittJets HCone

section Levels
variable [K : LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem lift_mono {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in adm,
    (AbcNumberFields.LiftsT.er s) a ≤ (AbcNumberFields.LiftsT.er s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_er_ti_pos_antitone_atScale, ev_pos] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem SmallLifts.mono {j a a' c c' : ℕ} (h : SmallLifts d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    SmallLifts d n C₀ j a' c' := by
  filter_upwards [h, lift_mono ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem SizedLifts.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SizedLifts d n C₀ C₁ j a c) (hc : c ≤ c') :
    SizedLifts d n C₀ C₁ j a c' := by
  filter_upwards [h, lift_mono (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]

end Levels

open Classical in
def LiftsAt {A : Arith} (d : Degree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), Jets (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        Jets (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').CurveNorms ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : NameSampleSpace → ℤ), C * t ≤ z → z ≤ C₁ * J → HasSize J z L →
        ∃ (y : A.M.F) (bad : Finset ℕ), A.Fin' y ∧ y.mean = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * wd (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (bad.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ bad → ∀ (E : NameSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset Name), Unif E →
            Var.IsVariableOn (Setoid.ker E) I → Var.IsVariableOn (Setoid.ker L) I →
            nameCountingProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end AbcNumberFields.LiftsT
