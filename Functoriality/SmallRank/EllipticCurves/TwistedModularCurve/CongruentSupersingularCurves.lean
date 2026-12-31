import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.ConditionAtResidualPrime
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.TorsionMatrices
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalConditions
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver GoodAt)
open MoretBaillyTheory (yc IsTorsionBasis₂ Eqv SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion (apply_eq_self_of_mem_gal₂ eqv_conj det_reduction_eq_toZMod_det)
noncomputable section
namespace TotallyRealModularity.P.Z

theorem Sd_congr {l : ℕ} {O : ValuationSubring Qb} {a₂ a₄ a₂' a₄' ν : Qb} (h : SupersingularReductionData l O a₂ a₄ ν)
    (h2 : O.valuation (a₂' - a₂) < 1) (h4 : O.valuation (a₄' - a₄) < 1) : SupersingularReductionData l O a₂' a₄' ν := by
  have i2 : O.valuation a₂ ≤ 1 := h.int.a₂
  have i4 : O.valuation a₄ ≤ 1 := h.int.a₄
  have m := O.mem_of_valuation_le_one
  obtain ⟨hν1, hν2⟩ := h.nu
  lift a₂' to O using m _ (S.le_of O i2 h2)
  lift a₄' to O using m _ (S.le_of O i4 h4)
  lift a₂ to O using m _ i2
  lift a₄ to O using m _ i4
  lift ν to O using m _ hν1.le
  rw [← S.res_eq] at h2 h4
  have eh : ∀ a b : O, hs l (cv (a : Qb) b) = (hs l (cv a b) : O) := fun a b => (S.hs_map O.subtype l a b).symm
  have eD : ∀ a b : O, (cv (a : Qb) b).Δ = ((cv a b).Δ : O) := fun a b => (S.Δ_map O.subtype a b).symm
  have ee : ∀ a b : O, (ν : Qb) ^ (l ^ 2 - 1) * ((cv (a : Qb) b).preΨ' l).eval 0 + 1 =
      (ν ^ (l ^ 2 - 1) * ((cv a b).preΨ' l).eval 0 + 1 : O) := fun a b => by
    have := (S.ev_map O.subtype l a b 0).symm
    simp only [map_zero, ValuationSubring.coe_subtype] at this
    simp [this]
  refine ⟨⟨h.int.a₁, O.valuation_le_one _, h.int.a₃, O.valuation_le_one _, h.int.a₆, S.one_of O h.int.Δ ?_⟩, ?_,
    hν1, ?_⟩
  · rw [eD, eD, ← S.res_eq, S.Δ_map, S.Δ_map, h2, h4]
  · have := h.hs
    rw [eh, ← S.residue_eq_zero_iff_valuation_lt_one₆, S.hs_map] at this ⊢
    rwa [h2, h4]
  · rw [ee, ← S.residue_eq_zero_iff_valuation_lt_one₆] at hν2 ⊢
    simp only [map_add, map_mul, map_pow, S.ev_map, map_one, map_zero] at hν2 ⊢
    rwa [h2, h4]

lemma val_eq {l : ℕ} [Fact l.Prime] {O : ValuationSubring Qb} (vl : O.valuation (l : Qb) < 1) {x y : ZMod l}
    (h : O.valuation ((x.val : Qb) - y.val) < 1) : x = y := by
  by_contra hxy
  have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
  set k : ℕ := ((x - y)⁻¹).val with hk
  have e : ((k * ((x.val : ℤ) - y.val) - 1 : ℤ) : ZMod l) = 0 := by
    push_cast
    rw [hk, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, inv_mul_cancel₀ hd, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 e
  have e' : (1 : Qb) = k * ((x.val : Qb) - y.val) - l * c := by
    have := congrArg (Int.cast : ℤ → Qb) hc
    push_cast at this
    linear_combination -this
  have v1 : O.valuation ((k : Qb) * ((x.val : Qb) - y.val)) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (E.nat_mem O k) zero_le h
  have v2 : O.valuation ((l : Qb) * c) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le vl ((O.valuation_le_one_iff _).2 (intCast_mem O c))
  have := Valuation.map_sub_lt _ v1 v2
  rw [← e', map_one] at this
  exact lt_irrefl _ this

lemma SEq_torsion_of_supersingular (unr : Unr) (ss : SupersingularTorsionUnramified) (alg : Alg) (om2 : LevelTwoFundamentalCharacter) {l : ℕ} [Fact l.Prime] (h5 : 5 ≤ l) {F N : Fld} {P : Ideal Zb}
    {O : ValuationSubring Qb} {r : Rep 2 (ZMod l)} {a b ν : Qb} (hE : IsEllipticCurveOver F (cv a b)) (hUF : UnramIn l F)
    (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (hO : IsValuationRingOf O P) (hloc : AutomorphyLiftingStatement.loc F P ≤ Gal N) (hν : ν ∈ N) (hsd : SupersingularReductionData l O a b ν)
    (hc : AutomorphyLiftingStatement.loc F P ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ 2 - 1))) (hlv : HasLevelTwoFundamentalTrace (AutomorphyLiftingStatement.loc F P) P r) (hr : IsHom (Gal F) r)
    (hdet : ∀ g ∈ Gal F, (r g).val.det = eb l g) {β : (Fin 2 → ZMod l) →+ Pt (cv a b)} (hβ : IsTorsionBasis₂ _ l β) :
    SEq _ β (AutomorphyLiftingStatement.loc F P) r := by
  have hp : l.Prime := Fact.out
  obtain ⟨hadd, -, -, -, htl⟩ := EllipticTateModule.L.existenceProperty F _ hE
  obtain ⟨⟨e, ρ, hT⟩, hT2⟩ := htl l
  obtain ⟨hρ, -⟩ := hT2 e ρ hT
  obtain ⟨R, hRh, hRd, hRE⟩ := MoretBaillyTheory.TorsionBasisGaloisMatrices.basis_rep MoretBaillyTheory.torsionBasisReduction_holds hE hadd hT hρ hβ
  have hRd' : ∀ g ∈ Gal F, (R g).val.det = eb l g := fun g hg => by
    rw [hRd, det_reduction_eq_toZMod_det, EllipticTateModule.L.tateDeterminantCyclotomic_holds l F _ e ρ hE hT g hg]; rfl
  have hH : AutomorphyLiftingStatement.loc F P ≤ Gal F := inf_le_right
  have vl : O.valuation (l : Qb) < 1 := by simpa using ((hO (l : Zb)).2.1 hlP)
  have uns := unr.2.1 P O hP hO
  have hIH : Ine P ≤ AutomorphyLiftingStatement.loc F P := fun g hg => ⟨Ine_le_Dec P hg, hUF P hP hlP hg⟩
  have small : ∀ z : Qb, (∀ g ∈ AutomorphyLiftingStatement.loc F P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation (l : Qb) :=
    fun z hz hv => uns.2.2 l hp hlP z (fun g hg => hz g (hIH hg)) hv
  obtain ⟨π, hπ, hπt⟩ := hlv
  have key := ss l O a b ν π (AutomorphyLiftingStatement.loc F P) β hp h5 vl hsd hπ (fun g hg => ⟨uns.2.1 g hg.1, apply_eq_self_of_mem_gal₂ hg.2 hE.a₂,
    apply_eq_self_of_mem_gal₂ hg.2 hE.a₄, apply_eq_self_of_mem_gal₂ (hloc hg) hν, fun ξ hξ =>
      apply_eq_self_of_mem_gal₂ (hc hg) (IntermediateField.subset_adjoin _ _ hξ)⟩) small hβ
  have hlv' : HasLevelTwoFundamentalTrace (AutomorphyLiftingStatement.loc F P) P R := ⟨π, hπ, fun g hg O' hO' => by
    rw [uns.1 O' hO']; exact key g hg _ (hRE g (hH hg))⟩
  have ht : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (r g).val.trace = (R g).val.trace := fun g hg => by
    refine val_eq vl ?_
    have := Valuation.map_sub_lt _ (hπt g hg O hO) (key g hg _ (hRE g (hH hg)))
    rwa [sub_sub_sub_cancel_right] at this
  have hd : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (r g).val.det = (R g).val.det := fun g hg => by
    rw [hdet g (hH hg), hRd' g (hH hg)]
  have hRH : IsHom (AutomorphyLiftingStatement.loc F P) R := fun x hx y hy => hRh x (hH hx) y (hH hy)
  have hrH : IsHom (AutomorphyLiftingStatement.loc F P) r := fun x hx y hy => hr x (hH hx) y (hH hy)
  obtain ⟨g₀, hg₀, hns, hcom⟩ := om2 l P (AutomorphyLiftingStatement.loc F P) R h5 hP hlP hIH (fun g hg => ⟨hg.1, hc hg⟩) hRH
    (fun g hg => hRd' g (hH hg)) hlv'
  obtain ⟨X, hX, hXc⟩ := alg l (AutomorphyLiftingStatement.loc F P) r R (by omega) hrH hRH (fun g hg => ⟨ht g hg, hd g hg⟩) g₀ (hIH hg₀)
    (by rwa [ht g₀ (hIH hg₀), hd g₀ (hIH hg₀)]) hcom
  refine ⟨X.val, hX, fun σ hσ => eqv_conj (hRE σ (hH hσ)) ?_⟩
  rw [← Units.val_mul, ← Units.val_mul, hXc σ hσ]
end TotallyRealModularity.P.Z
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt IsIntegralUnitDiscriminant IsValuationRingOf IsEllipticCurveOver GoodAt)
open MoretBaillyTheory (IsTorsionBasis₂ SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion (apply_eq_self_of_mem_gal₂)
open TotallyRealModularity.P.E (PlacesOverResidualPrime key good_of fam_congr nat_mem)
noncomputable section
namespace TotallyRealModularity.P
namespace Z
abbrev PeuRamifieePlaces (l : ℕ) (S : Finset (Ideal Zb)) (F : Fld) (r : Rep 2 (ZMod l)) [Fact l.Prime] : Type :=
  {i : PlacesOverResidualPrime l S // TotallyRealModularity.Peu F i.1 r}
end Z
open Z

end TotallyRealModularity.P
end
end
