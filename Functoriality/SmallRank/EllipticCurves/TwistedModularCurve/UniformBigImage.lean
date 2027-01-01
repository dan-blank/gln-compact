import Functoriality.SmallRank.EllipticCurves.GaloisImage.BigImage
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageStatements
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.BigImageChebotarev
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.ResidualFullImage
open scoped Classical Matrix Pointwise
noncomputable section
namespace MoretBaillyTheory.BigImageEllipticCurve

theorem bigImageUniform_aux (hCh : CharactersWithLocalConditions.Chebotarev) (hH : AutomorphyLiftingStatement.Hermite) (hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticTateModule.T.GoodReductionBasics) (hT : EllipticTateModule.T.TateModuleGoodReduction)
    (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hO : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (h5 : EllipticTateModule.T.FiveTorsionSplitOrdinary) (hR : EllipticTateModule.T.CyclotomicPowerReciprocity) (hI : EllipticTateModule.T.AbelianInertiaImages) (hS : EllipticTateModule.T.SplitPrimesBoundedPPart)
    (hK : EllipticTateModule.T.HalfCartanSubgroups) : MoretBaillyTheory.T.BigImageUniform := by
  intro k W hTR ov hnD
  have hfd := hTR.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨⟨B, hgood⟩, -⟩ := hB k W ov
  refine ⟨B, fun c => ?_⟩
  have h5f : FiniteDimensional ℚ (tf k W 5) := ((hX k W ov).2.2.2.1 5 (by norm_num)).1
  obtain ⟨c0, hc0⟩ := hS.1 (tf k W 5) ∅ h5f
  obtain ⟨p, hp, hpb, hpS, -⟩ := hc0 (5 + B.sup id)
  obtain ⟨P₀, hP₀, hpP⟩ := exists_over hp
  obtain ⟨a, ha⟩ := hgood P₀ hP₀ (off_big hP₀ hp hpP (by omega))
  obtain ⟨hq, hna, hlt⟩ := h5 k W p P₀ a ov hp (by omega) hpS hP₀ hpP ha
  have hne : P₀.under (𝓞 k) ≠ ⊥ := fun e => by
    have : (p : 𝓞 k) ∈ P₀.under (𝓞 k) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpP
    rw [e, Ideal.mem_bot] at this
    exact hp.ne_zero (by exact_mod_cast this)
  obtain ⟨h, π, h0, hspan⟩ := principal k hfd _ hne
  obtain ⟨M, M0, hMB⟩ := bound k hfd B c
  have hm0 : 0 < 2 * M * h := by positivity
  obtain ⟨s, hs, hL⟩ := lucas a p (Nat.prime_iff_prime_int.1 hp) hna hlt (2 * M * h) hm0
  obtain ⟨ba, hba⟩ := avoid k hTR π (2 * M) s ((p : ℤ) ^ (2 * M * h)) hs
  obtain ⟨C, hC⟩ := hK
  obtain ⟨NK, hNK, hher⟩ := hH k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, K ≤ NK → k ≤ K → k.relfinrank K = 2 →
      ∀ (l : ℕ) [Fact l.Prime] (r : G → GL (Fin 2) (ZMod l)), b' < l → ResidualRepBasisProperties k W r →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := fun K => by
    by_cases h : K ≤ NK ∧ k ≤ K ∧ k.relfinrank K = 2
    · have fK : FiniteDimensional ℚ K := Module.Finite.of_injective
        (IntermediateField.inclusion h.1).toLinearMap (IntermediateField.inclusion h.1).injective
      obtain ⟨b', hb'⟩ := dihedral_quadratic_field_false_of_lt hI hfd hnD hgood fK h.2.1 h.2.2
      exact ⟨b', fun _ _ _ => hb'⟩
    · exact ⟨0, fun a1 a2 a3 => (h ⟨a1, a2, a3⟩).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  obtain ⟨b0, hb0⟩ := nat_bound hP₀
  refine ⟨5 + B.sup id + ba + C + bm + b0, fun l _ hlb hsp5 hcl => ?_⟩
  have hl : l.Prime := Fact.out
  have hspk : SplC l k := fun P a b => (hsp5 P a b).trans (Gal_anti le_sup_left)
  have hord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt k W P a ∧ ¬ (l : ℤ) ∣ a := by
    intro P hP hlP
    obtain ⟨a, ha⟩ := hgood P hP (off_big hP hl hlP (by omega))
    exact ⟨a, ha, (h5 k W l P a ov hl (by omega) hsp5 hP hlP ha).2.1⟩
  refine ⟨hord, fun e ρ ht => ?_⟩
  obtain ⟨P, hP, hlP⟩ := exists_over hl
  obtain ⟨a1, ha1, hna1⟩ := hord P hP hlP
  obtain ⟨X, x1, x2, -⟩ := hO l k W e ρ P a1 ov ht hP ha1 hlP hna1
  let Z := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) X
  have pk := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord Z
  have hv : ∀ g, (Z * md ρ g * Z⁻¹).val = (X * ρ g * X⁻¹).val.map PadicInt.toZMod := fun g => by
    have : Z * md ρ g * Z⁻¹ = Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) (X * ρ g * X⁻¹) := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [this]; rfl
  have hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d := by
    intro P hP hlP d
    obtain ⟨u, hu⟩ := um_surjective d
    obtain ⟨g, hg, e⟩ := hI.2.1 l P hP hlP u
    exact ⟨g, hg, by rw [show ez l g = u from e]; exact hu⟩
  have half : ∀ d : (ZMod l)ˣ, ∃ h ∈ img pk.hom, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = d := by
    intro d
    obtain ⟨g, hg, e⟩ := hcy P hP hlP d
    have hk : g ∈ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP) hg
    have v10 : (Z * md ρ g * Z⁻¹).val 1 0 = 0 := by
      rw [hv, Matrix.map_apply, x1 g ⟨Ine_le_Dec P hg, hk⟩, map_zero]
    have v11 : (Z * md ρ g * Z⁻¹).val 1 1 = 1 := by
      rw [hv, Matrix.map_apply, x2 g ⟨hg, hk⟩, map_one]
    have dd := pk.det g hk
    rw [e, Matrix.det_fin_two, v10, v11] at dd
    exact ⟨_, ⟨g, hk, rfl⟩, v10, v11, by simpa using dd⟩
  rcases (hC l (img pk.hom) (by omega)).1 half with hi | ⟨X', hX'⟩
  · exact full_of hD ov ht (Z := Z) fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩
  exfalso
  have pk' := residualRepBasisProperties_of_ordinary hX hT hD hO ov ht hord (X' * Z)
  let r' : G → GL (Fin 2) (ZMod l) := fun g => X' * Z * md ρ g * (X' * Z)⁻¹
  have hr' : ∀ g, r' g = X' * (Z * md ρ g * Z⁻¹) * X'⁻¹ := fun g => by
    simp only [r', mul_inv_rev, mul_assoc]
  have nB : ¬ ∀ g ∈ Gal k, (r' g).val 1 0 = 0 :=
    noB pk' hI hR hfd hspk rfl hP₀ ha (hb0 l hl (by omega)) hq hspan hL (hba l (by omega)) hgood hMB
      (fun p' h1 h2 => hcl p' h1 h2)
  rcases hX' with st | dd
  · exact nB fun g hg => by
      rw [hr']; exact st _ ⟨g, hg, rfl⟩
  · have hda : ∀ g ∈ Gal k, dg (r' g).val ∨ ad (r' g).val := fun g hg => by
      rw [hr']; exact (dd _ ⟨g, hg, rfl⟩).imp And.symm id
    have hne : ∃ g ∈ Gal k, ¬ dg (r' g).val := by
      by_contra hn
      simp only [not_exists, not_and, not_not] at hn
      exact nB fun g hg => (hn g hg).2
    obtain ⟨K, fK, hkK, h2, hun, had⟩ := exK pk' hfd hspk (by omega) hgood hcy hda hne
    have hKN : K ≤ NK := hher K fK hkK h2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K hKN hkK h2 l r' (by omega) pk' hun had

end MoretBaillyTheory.BigImageEllipticCurve
end
end
namespace MoretBaillyTheory
theorem bigImageUniform_of (hCh : CharactersWithLocalConditions.Chebotarev) (hH : AutomorphyLiftingStatement.Hermite) (hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticTateModule.T.GoodReductionBasics) (hT : EllipticTateModule.T.TateModuleGoodReduction)
    (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hO : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (h5 : EllipticTateModule.T.FiveTorsionSplitOrdinary) (hR : EllipticTateModule.T.CyclotomicPowerReciprocity) (hI : EllipticTateModule.T.AbelianInertiaImages) (hS : EllipticTateModule.T.SplitPrimesBoundedPPart)
    (hK : EllipticTateModule.T.HalfCartanSubgroups) : MoretBaillyTheory.T.BigImageUniform :=
  BigImageEllipticCurve.bigImageUniform_aux hCh hH hX hB hT hD hO h5 hR hI hS hK
theorem bigImageChebotarev_of_bigImageUniform (hCh : CharactersWithLocalConditions.Chebotarev) (hI : EllipticTateModule.T.AbelianInertiaImages) (hu : MoretBaillyTheory.T.BigImageUniform) : MoretBaillyTheory.T.BigImageChebotarev :=
  BigImageEllipticCurve.bigImageChebotarev_aux hCh hI hu
end MoretBaillyTheory
namespace MoretBaillyTheory
open EllipticTateModule EllipticTateModule.L
theorem bigImageUniform_holds : T.BigImageUniform :=
  bigImageUniform_of cheb WeilDeligneTheory.hermite L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.ordinaryUnramifiedQuotient_holds L.fiveTorsionSplitOrdinary_holds EllipticTateModule.rec EllipticTateModule.ine (EllipticTateModule.sel cheb) EllipticTateModule.dck
theorem bigImageChebotarev_holds : T.BigImageChebotarev := bigImageChebotarev_of_bigImageUniform cheb EllipticTateModule.ine bigImageUniform_holds
end MoretBaillyTheory
