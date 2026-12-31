import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.FrobeniusRatioPlaces
import Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
namespace LiftingCoefficientField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th2 AutomorphyLifting.AuxiliaryPlaceCoefficients
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem isAttachedHalfExponent_congr_iso {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R R₂ : Rep n (Ol l)} (h : IsAttachedHalfExponent π ι e R) (r : IsRep (Gal K) R₂)
    (i : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen R₂)) : IsAttachedHalfExponent π ι e R₂ := by
  obtain ⟨-, B, hB⟩ := h
  refine ⟨r, B, fun P hP hO => ?_⟩
  obtain ⟨s, u, f⟩ := hB P hP hO
  obtain ⟨X, hX⟩ := i
  refine ⟨s, fun g hg => gen_inj ?_, fun φ hφ => ?_⟩
  · change gen R₂ g = gen (fun _ => 1) g
    rw [hX g hg.2, show gen R g = 1 by simp [gen, u g hg]]
    simp [gen]
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, charpoly_conj]
    exact f φ hφ

theorem out_iso {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin a)}
    {R R' : Rep a (Ol l)} {U : Set (Ideal Zb)} (h : Out ι π R U) (hR : IsRep (Gal K) R')
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen R')) : Out ι π R' U :=
  ⟨h.1, isAttachedHalfExponent_congr_iso h.2.1 hR hi, h.2.2⟩

end LiftingCoefficientField
end AutomorphyLifting.E
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.E

open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th3 LiftingCoefficientField in
theorem iharaAvoidanceParahoricEveryRank_of_tameGal (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hS2 : AutomorphyLifting.E.SystemLargePrime) (hCI : PolarisedDeformation.C.CopIrr) (hCF : PolarisedDeformation.C.CopFlat) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing)
    (hFL : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hTG : TameTaylorWilesSystems.T.TameGal)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq) : AutomorphyLifting.E.IharaAvoidanceParahoricEveryRank := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hS2 a
  obtain ⟨C₂, hC₂⟩ := hFL a (a - 1)
  refine ⟨C₁ + C₂ + a, fun l _ K _ ι π' R' Y hk hLrg hY hB => ?_⟩
  have hl1 : C₁ < l := by have := hLrg.1; omega
  have hl2 : C₂ < l := by have := hLrg.1; omega
  have hla : a < l := by have := hLrg.1; omega
  have ha : 0 < a := by have := hk.one; omega
  have fK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  obtain ⟨T, hYT, hTr, hCov, hTm⟩ := th2.exists_representatives_cover_ell fK hY.dv Y.T
    (fun P hP => ⟨hY.reps.1 P hP, .inl (T_U hP)⟩) hY.reps.2
  have hCov' : Cov l K T (∅ ∪ Y.U K) := by rwa [Set.empty_union]
  have hTm' : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ (∅ : Set (Ideal Zb)) ∪ Y.U K ∨ (l : Zb) ∈ P) := by
    rwa [Set.empty_union]
  have hne : T.Nonempty := by
    obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := ((hCov P hP).1 fun P' hP' => by simp [h0] at hP').2
    exact this hlP
  obtain ⟨E₀, fE₀, hE₀⟩ := hC₁ l K ι π' R' Y T hk ⟨hl1, hLrg.2⟩ hY hYT hCov
  let sh : Ideal Zb → Fld := fun _ => K
  let Xs : Ideal Zb → GL (Fin a) (kl l) := fun _ => 1
  let ψs : Ideal Zb → Fin a → G → (kl l)ˣ := fun _ _ _ => 1
  have hsh : ∀ P ∈ (∅ : Set (Ideal Zb)), ShD K P (red R') (sh P) (Xs P) (ψs P) := fun P hP => hP.elim
  classical
  obtain ⟨E₀', hle, fE₀', hmem⟩ := exists_finiteDimensional_ge_mem E₀ fE₀ (Y.T.biUnion fun P => Finset.univ.image (Y.c P))
  obtain ⟨E₁, hle1, fE₁, hE₁⟩ := exists_coefficientField_adequate_large_entries hk hB hY.dv hTr hCov hTm hne E₀' fE₀' Xs
  have hFLi : FLi l a := fun E k P ρb R ρ Z => hC₂ l E k P ρb R ρ Z hl2
  have key : ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∃ (d : ℕ)
      (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), (∀ b x, ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin a), Out ι π ((M₀ b).r x) (Y.U K) ∧
        Y.Lev ι b π) ∧
      (∀ b σ, GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K b P σ) →
        (b = true → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
          ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen ((M₀ b).r z))) ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T (red R') (TaylorWilesData₂.nil E) A r →
        (∀ P ∈ T, ((l : Zb) ∈ P ∨ P ∈ Y.T) → Lim (loc K P) (red R') A r (Y.S K false P)) →
        ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := fun E hE fE => by
    obtain ⟨hRes, hAdq, hLar, hXr⟩ := hE₁ E hE fE
    obtain ⟨d, M₀, hSys, hOut⟩ := hE₀ E (hle.trans (hle1.trans hE)) hRes
    exact ⟨d, M₀, hOut, core2 hPA hCI hCF hRw hTD hChi hIA hTG hBR hDL hDE hFLi fK hY hla ha hLrg.2
      (fun P m h => (hk.bf.ell P m h).1) hTr hYT hTm' sh Xs ψs hsh fE hRes hAdq hLar hXr (fun P hP j => hle1.trans hE
        (hmem _ (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))) hSys⟩
  refine ⟨fun b R hT hS hE => ?_, E₁, fE₁, fun E hE fE A r hl polarization_condition hunr hLim => ?_⟩
  · obtain ⟨d, M₀, hOut, hA, -⟩ := key E₁ le_rfl fE₁
    obtain ⟨γ, hγ⟩ := lift_iso hT.iso
    have hG := gpt_cj_of_red_eq hT hCov hγ
    obtain ⟨z, hz⟩ := hA b (cj γ R) hG (fun P hP => S_iso hY b fK (hTm P hP).1
      (hT.rep.mono inf_le_right) (isRep_conjRep₂ (hT.rep.mono inf_le_right) γ) (Iso.gen (iso_conjRep₂ γ R))
      (hS P (hTm P hP).1)) fun hb P hP => by
        have := exact_conj_matrix (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) γ) (hE hb P hP)
        simpa [gen, cj, map_mul, map_inv] using this
    obtain ⟨π, hπ, hL⟩ := hOut b z
    exact ⟨π, out_iso hπ hT.rep ((Iso.gen (iso_conjRep₂ γ R)).trans hz).symm, hL⟩
  · obtain ⟨d, M₀, -, -, hB'⟩ := key E hE fE
    refine hB' A r ⟨hl, polarization_condition, fun P hP hO _ g hg => hunr P hP (fun h => ((hCov P hP).1 hO).1 h)
      ((hCov P hP).1 hO).2 g hg, fun i => i.elim0⟩ fun P hP h => hLim P (hTm P hP).1 h

end AutomorphyLifting.E

end
end
