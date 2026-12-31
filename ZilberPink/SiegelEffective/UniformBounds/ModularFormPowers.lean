import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
import ZilberPink.Siegel.GaloisConjugation.Basic
import ZilberPink.Siegel.SpecialSubvarieties.FormPowers
set_option autoImplicit false

noncomputable section

namespace SiegelZilberPink.WeaklySpecialDomains

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem form_stab (hL2 : L2) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (Sp g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : stab g M ≤ Γ) (hf : IsForm Γ k f)
    {γ : Sp g} (hγ : γ ∈ stab g M) {τ : Pt g} (hτ : τ ∈ siegel g) :
    f (act γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (act γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) :=
  Or.inl (hf.inv γ (hΓ hγ) τ hτ)

private theorem norm_form_le (hL2 : L2) (hS7 : S7) (hA2 : A2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : stab g M ≤ Γ) (hf : IsForm Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ siegel g, ‖f τ‖ ≤ C * ‖thetaNull₂ M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, hred, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, hdec⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (Sp g ⧸ stab g M) := Fintype.ofFinite _
  choose C hC using fun q : Sp g ⧸ stab g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := hred τ hτ
  have hh : ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ ∈ stab g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : act γ.1 τ ∈ siegel g := hγ.1
  have hX := SiegelZilberPink.P1.act_mul hL2 ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ γ hτ
  have h1 : ‖f (act (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases form_stab hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (SiegelZilberPink.WeaklySpecialDomains.posSemidef_of_reduced hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (hdec _ ((hS7 g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖thetaNull₂ M (act γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have hCq : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have hE0 := norm_nonneg (den ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹.1 (act γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹.1 (act γ.1 τ)).det‖ = E at h2 h4 hE0
  have hE : E * δ ^ 2 ≤ D * ‖thetaNull₂ M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖thetaNull₂ M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (act ((QuotientGroup.mk γ : Sp g ⧸ stab g M).out)⁻¹.1
          (act γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖thetaNull₂ M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖thetaNull₂ M τ‖ ^ (2 * k)) := by ring
  have key' := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact key'

private theorem aForm_pow (hL2 : L2) (hS7 : S7) (hA2 : A2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} {k : ℕ} {f : Pt g → ℂ} (hΓ : stab g M ≤ Γ) (hf : IsForm Γ k f) :
    IsThetaLikeForm M (2 * SiegelZilberPink.WeaklySpecialDomains.thetaExp g M * k) fun τ => f τ ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M := by
  obtain ⟨C, hC⟩ := norm_form_le hL2 hS7 hA2 hl hΓ hf
  obtain ⟨-, -, -, hnul, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact hnul τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have hkey := SiegelZilberPink.WeaklySpecialDomains.pow_two_mul_eq hB γ hτ (hnul τ hτ) hs
    show f (act γ.1 τ) ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M = s ^ (2 * SiegelZilberPink.WeaklySpecialDomains.thetaExp g M * k) * f τ ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M
    rw [pow_mul s (2 * _) k, hkey]
    rcases form_stab hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(SiegelZilberPink.WeaklySpecialDomains.thetaExp_even g M).neg_pow]; ring
  · calc ‖f τ ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M‖ = ‖f τ‖ ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M := norm_pow _ _
      _ ≤ (|C| * ‖thetaNull₂ M τ‖ ^ (2 * k)) ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ SiegelZilberPink.WeaklySpecialDomains.thetaExp g M * ‖thetaNull₂ M τ‖ ^ (2 * SiegelZilberPink.WeaklySpecialDomains.thetaExp g M * k) := by ring

end SiegelZilberPink.WeaklySpecialDomains

open SiegelZilberPink.WeaklySpecialDomains in
theorem SiegelZilberPink.WeaklySpecialDomains.exists_pow_modularForm_thetaForm : SiegelZilberPink.L2 → SiegelZilberPink.S7 → SiegelZilberPink.A2 → SiegelZilberPink.ThetaUpperBound → ∀ g M 𝒯, Lvl g M 𝒯 → ∃ e : ℕ, 0 < e ∧
    (∀ (Γ : Subgroup (Sp g)) k f, stab g M ≤ Γ → IsForm Γ k f → IsThetaLikeForm M (2 * e * k) fun τ => f τ ^ e) ∧
    ∀ k (P : MvPolynomial (LevelCharacteristic g M) ℂ), P.IsHomogeneous k →
      IsForm (stab g M) (e * k) fun τ => MvPolynomial.eval (thetaNull₂ M τ) P ^ (2 * e) := by
  intro hL2 hS7 hA2 hTH1 g M 𝒯 hl
  exact ⟨SiegelZilberPink.WeaklySpecialDomains.thetaExp g M, SiegelZilberPink.WeaklySpecialDomains.thetaExp_pos hl.1, fun Γ k f hΓ hf => aForm_pow hL2 hS7 hA2 hl hΓ hf,
    fun k P hP => SiegelZilberPink.WeaklySpecialDomains.isForm_pow hL2 hA2 hTH1 hl k P hP⟩
