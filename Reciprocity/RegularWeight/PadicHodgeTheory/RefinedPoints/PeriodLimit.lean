import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
section

open scoped Matrix TensorProduct
open PadicHodge Filter

namespace PeriodModule
namespace SequenceMemberLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem big_mono {H : Subgroup (Γ p)} {E F : PadicCoeffField p} (h : Big H E) (hEF : E ≤ F) : Big H F :=
  fun a ha γ => hEF (h a ha γ)

def upU {E' F : PadicCoeffField p} (h : E' ≤ F) (η' : Γ p → (OE E')ˣ) (g : Γ p) : (OE F)ˣ := Units.map (inc h).toMonoidHom (η' g)

theorem qpBarCharacter_extendCoefficients {E' F : PadicCoeffField p} (h : E' ≤ F) (η' : Γ p → (OE E')ˣ) : chL (upU h η') = chL η' := by
  funext g
  apply Units.ext
  ext a b
  rfl

theorem isContinuousRep_extendCoefficients {H : Subgroup (Γ p)} {E' F : PadicCoeffField p} (h : E' ≤ F) (η' : Γ p → (OE E')ˣ)
    (hη : Rp H (fun g => Matrix.diagonal fun _ : Fin 1 => ((η' g : (OE E')ˣ) : OE E'))) :
    Rp H (fun g => Matrix.diagonal fun _ : Fin 1 => ((upU h η' g : (OE F)ˣ) : OE F)) := by
  have := FirstBlockPeriod.isContinuousRep_map (inc h).toRingHom hη
  convert this using 2 with g
  rw [Matrix.diagonal_map (map_zero _)]
  rfl

theorem cmp_restr {E F : PadicCoeffField p} (hEF : E ≤ F) {δ : Γ p} {σ : Sg F} (h : Cmp δ σ) :
    Cmp δ (σ.comp (IntermediateField.inclusion hEF)) := fun a => h (IntermediateField.inclusion hEF a)

theorem member (hW : WCrisK1 p) {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    {H : Subgroup (Γ p)} {f N g i : ℕ} (hBig : Big H E) (hrd : RDx H f) (hEE' : E ≤ E') {r : LRep p N}
    {wt : Γ p → Fin N → ℤ} {a : Fin N → Qp p} (hr : Classicality.IsRefinedCrystallinePoint H f wt a r) {η' : Γ p → (OE E')ˣ} {ew : Γ p → ℤ}
    (hη : Classicality.IsCrystallineCharacter H f η' (∏ l : Fin N, if l.val < i then a l else 1) ew) (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hew : ∀ δ, ew δ ≤ g + partialWeightSum (wt δ) i) (k : Sg E → ℕ)
    (hk : ∀ δ σ, Cmp δ σ → (k σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew δ) :
    ∃ (F : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] F) (hEF : E ≤ F) (ρF : Γ p → GL (Fin N) (OE F)) (ηF : Γ p → (OE F)ˣ),
      (∀ h ∈ H, ∀ a b, (((ρF h).val a b : OE F) : Qp p) = (r h).val a b) ∧
      (∀ h, ((ηF h : OE F) : Qp p) = ((η' h : OE E') : Qp p)) ∧
      Rp H (twistedExteriorPower₂ i (fun h => (ρF h).val) ηF) ∧
      HasPer H (twistedExteriorPower₂ i (fun h => (ρF h).val) ηF) (AlgHom.id ℤ_[p] (OE F)) g
        (fun σ' => k (σ'.comp (IntermediateField.inclusion hEF))) := by
  obtain ⟨⟨hrep, hnorm, E₀, hE₀, hent⟩, hcr, hdb, hinj, A₀, hfm, hcp⟩ := hr
  obtain ⟨hηrp, hηcr, hηfm, hηdb⟩ := hη
  let F : PadicCoeffField p := E' ⊔ E₀
  have hE'F : E' ≤ F := le_sup_left
  have hE₀F : E₀ ≤ F := le_sup_right
  have hEF : E ≤ F := hEE'.trans hE'F
  have hentF : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F := fun g hg a b => hE₀F (hent g hg a b)
  have hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1 := fun g hg a b => (hnorm g hg a b).1
  let ρF := WedgeCloseness.lg hrep hentF hn
  have heq : ∀ h ∈ H, r h = toL ρF h := fun h hh => (WedgeCloseness.toQpBarRep_integralModel hrep hentF hn h hh).symm
  let ηF := upU hE'F η'
  have hrpρ : Rp H (fun h => (ρF h).val) := WedgeCloseness.rp_lg_val hrep hentF hn
  refine ⟨F, inferInstance, hEF, ρF, ηF, fun h hh a b => ?_, fun h => rfl,
    FirstBlockPeriod.isContinuousRep_exteriorPowerTwist i hrpρ (isContinuousRep_extendCoefficients hE'F η' hηrp), ?_⟩
  · rw [heq h hh]
    rfl
  · refine hW F H N g f i ρF ηF A₀ a wt ew (fun σ' => k (σ'.comp (IntermediateField.inclusion hEF)))
      (big_mono hBig hEF) hrpρ (WedgeCloseness.crys_congr heq hcr) hrd (WedgeCloseness.frobeniusMatrix_congr₄ heq hfm) hcp hinj hi1 hiN
      (by rw [qpBarCharacter_extendCoefficients]; exact hηcr) (by rw [qpBarCharacter_extendCoefficients]; exact hηfm)
      (fun δ => ⟨(hdb δ).1.monotone, WedgeCloseness.deRhamBasis_congr_of_eqOn hrep.1 heq (hdb δ).2⟩)
      (fun δ => by rw [qpBarCharacter_extendCoefficients]; exact hηdb δ) hew (fun δ σ' hc => hk δ _ (cmp_restr hEF hc))


theorem ne_zero_of_frobeniusMatrix_scalar₂ {H : Subgroup (Γ p)} {ρ : LRep p 1} {f : ℕ} {a : Qp p}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) a)) : a ≠ 0 := by
  intro ha
  obtain ⟨W, -, w2⟩ := h
  have : Nontrivial (Qp p ⊗[ℤ_[p]] Bcris p) := PadicHodge.V.nontrivial_tens.1
  have e := congrFun (congrFun w2 0) 0
  simp [ha, Matrix.mul_apply] at e
  have hu : W.val 0 0 * (W⁻¹).val 0 0 = 1 := by
    have := congrFun (congrFun W.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  have := congrArg (coeffTensorMap (Qp p) (φB (p := p)))^[f] hu
  rw [← AlgHom.coe_pow, map_mul, map_one, AlgHom.coe_pow, e, zero_mul] at this
  exact zero_ne_one this

theorem norm_natCast_p_lt_one₂ : ‖(p : Qp p)‖ < 1 := by
  rw [npQ]; exact norm_p_lt

theorem norm_p_pos : 0 < ‖(p : Qp p)‖ := by
  rw [npQ]; exact norm_p_padicComplex_pos

theorem pi_ne {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (h : Classicality.EmbeddingRepresentatives H f T π) {δ : Γ p}
    (hδ : δ ∈ T) : π δ ≠ 0 := by
  intro h0
  have e := h.abs δ hδ
  have hf : 0 < f := h.rd.1.1
  have hc : T.card ≠ 0 := Finset.card_ne_zero.2 ⟨δ, hδ⟩
  rw [h0, norm_zero, zero_pow hc] at e
  exact (pow_pos (norm_p_pos (p := p)) f).ne e

theorem initialSum_add_mul {N : ℕ} (w s : Fin N → ℤ) (c : ℤ) (i : ℕ) : partialWeightSum (fun l => w l + c * s l) i = partialWeightSum w i + c * partialWeightSum s i := by
  unfold partialWeightSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring


end
end SequenceMemberLimit

end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace CrystallineCoefficientExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem crystallineCharacter_extendCoefficients {E E' : PadicCoeffField p} (hE : E ≤ E') {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p}
    {e : Γ p → ℤ} (h : Classicality.IsCrystallineCharacter H f η A e) : Classicality.IsCrystallineCharacter H f (SequenceMemberLimit.upU hE η) A e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨SequenceMemberLimit.isContinuousRep_extendCoefficients hE η h1, ?_, ?_, ?_⟩ <;> rw [SequenceMemberLimit.qpBarCharacter_extendCoefficients] <;> assumption

end
end CrystallineCoefficientExtension
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace FrobeniusProductIdentity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coe_extendCoefficients {E F : PadicCoeffField p} (h : E ≤ F) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    (((SequenceMemberLimit.upU h η g : (OE F)ˣ) : OE F) : Qp p) = (((η g : (OE E)ˣ) : OE E) : Qp p) := rfl

theorem crys_prod (hCL : CrystallineCharacterLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f r : ℕ} (η₀ : Γ p → (OE E)ˣ) (A₀ : Qp p)
    (e₀ : Γ p → ℤ) (h₀ : Classicality.IsCrystallineCharacter H f η₀ A₀ e₀) (Θ : Fin r → Γ p → (OE E)ˣ) (AΘ : Fin r → Qp p)
    (eΘ : Fin r → Γ p → ℤ) (hΘ : ∀ l, Classicality.IsCrystallineCharacter H f (Θ l) (AΘ l) (eΘ l)) (n : Fin r → ℤ) (s : Finset (Fin r)) :
    Classicality.IsCrystallineCharacter H f (∏ l ∈ s, Θ l ^ n l) (∏ l ∈ s, AΘ l ^ n l) (∑ l ∈ s, n l • eΘ l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hCL.zpow E H f η₀ A₀ e₀ 0 h₀
    simpa using this
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact hCL.mul E H f _ _ _ _ _ _ (hCL.zpow E H f _ _ _ (n a) (hΘ a)) ih

theorem crys_char (hCL : CrystallineCharacterLaws p) {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (hE : E ≤ E₁)
    (hE₁ : FiniteDimensional ℚ_[p] E₁) {H : Subgroup (Γ p)} {f r : ℕ} (hR : RDx H f)
    (η₀ : Γ p → (OE E)ˣ) (A₀ : Qp p) (e₀ : Γ p → ℤ) (h₀ : Classicality.IsCrystallineCharacter H f η₀ A₀ e₀)
    (Θ : Fin r → Γ p → (OE E)ˣ) (AΘ : Fin r → Qp p) (eΘ : Fin r → Γ p → ℤ)
    (hΘ : ∀ l, Classicality.IsCrystallineCharacter H f (Θ l) (AΘ l) (eΘ l)) (n : Fin r → ℕ) (u : Γ p → (OE E₁)ˣ) (z : Qp p)
    (hu : IsUnramifiedCharWithValue₂ H f u z) (χ : Γ p → (OE E₁)ˣ)
    (hχ : ∀ γ ∈ H, (((χ γ : (OE E₁)ˣ) : OE E₁) : Qp p) = (((η₀ γ : (OE E)ˣ) : OE E) : Qp p) *
      (∏ l, (((Θ l γ : (OE E)ˣ) : OE E) : Qp p) ^ n l) * (((u γ : (OE E₁)ˣ) : OE E₁) : Qp p)) :
    Classicality.IsCrystallineCharacter H f χ (A₀ * (∏ l, AΘ l ^ (n l : ℤ)) * z) (fun δ => e₀ δ + ∑ l, (n l : ℤ) * eΘ l δ) := by
  have hP := crys_prod hCL η₀ A₀ e₀ h₀ Θ AΘ eΘ hΘ (fun l => (n l : ℤ)) Finset.univ
  have h1 := hCL.mul E H f _ _ _ _ _ _ h₀ hP
  have h2 := hCL.fld E E₁ H f _ (SequenceMemberLimit.upU hE (η₀ * ∏ l, Θ l ^ (n l : ℤ))) _ _ inferInstance hE₁
    (fun h _ => coe_extendCoefficients hE _ h) h1
  have h3 := hCL.mul E₁ H f _ _ _ _ _ _ h2 (hCL.unr E₁ H f u z hE₁ hR hu)
  have h4 := hCL.fld E₁ E₁ H f _ χ _ _ hE₁ hE₁ (fun γ hγ => by
    rw [hχ γ hγ]
    simp [coe_extendCoefficients, Finset.prod_apply]) h3
  convert h4 using 1
  funext δ
  simp [Finset.sum_apply]

theorem zpow_sum_ne {F : Type} [Field F] {r : ℕ} (π : F) (hπ : π ≠ 0) (n : Fin r → ℕ) (sl : Fin r → ℤ)
    (s : Finset (Fin r)) : π ^ (∑ l ∈ s, (n l : ℤ) * sl l) = ∏ l ∈ s, (π ^ sl l) ^ n l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hπ, ih, mul_comm (n a : ℤ), zpow_mul, zpow_natCast]

theorem frob_id {F ι : Type} [Field F] {r : ℕ} (Q U X : F) (T : Finset ι) (π : ι → F) (hπ : ∀ δ ∈ T, π δ ≠ 0)
    (s0 : ι → ℤ) (sl : Fin r → ι → ℤ) (w : Fin r → F) (hw : ∀ l, w l ≠ 0) (n : Fin r → ℕ) :
    (Q * U * ∏ δ ∈ T, π δ ^ s0 δ) * (∏ l, (w l * ∏ δ ∈ T, π δ ^ sl l δ) ^ (n l : ℤ)) * (X / ∏ l, w l ^ (n l : ℤ)) =
      Q * (U * X) * ∏ δ ∈ T, π δ ^ (s0 δ + ∑ l, (n l : ℤ) * sl l δ) := by
  have e1 : ∀ δ ∈ T, π δ ^ (s0 δ + ∑ l, (n l : ℤ) * sl l δ) = π δ ^ s0 δ * ∏ l, (π δ ^ sl l δ) ^ n l := by
    intro δ hδ
    rw [zpow_add₀ (hπ δ hδ), zpow_sum_ne (π δ) (hπ δ hδ) n (fun l => sl l δ)]
  have e2 : (∏ l, (w l * ∏ δ ∈ T, π δ ^ sl l δ) ^ (n l : ℤ)) =
      (∏ l, w l ^ n l) * ∏ δ ∈ T, ∏ l, (π δ ^ sl l δ) ^ n l := by
    simp only [zpow_natCast, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    rw [Finset.prod_comm]
  have hW : (∏ l, w l ^ n l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hw l)
  rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, e2]
  simp only [zpow_natCast]
  field_simp

end
end FrobeniusProductIdentity
end PeriodModule
end
