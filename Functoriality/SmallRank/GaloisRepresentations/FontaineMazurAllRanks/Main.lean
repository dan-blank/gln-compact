import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicAutomorphicInduction
import Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.TensorReducibility
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.FrobeniusAndRoots
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.HalfIntegralExponentCharacter
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.BrauerData
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.MatchingFunction
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MackeyFormula
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.FrobeniusData
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicHypotheses
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ActionOnRootsOfUnity
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.PadicRootsOfUnity
import Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.Main
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Goursat
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.ChebotarevDegreeOne
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.RootsOfUnitySums
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.HarrisTrick
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.AutomorphicTheorems
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedSupports
import Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.CuspFormInfinityType
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.EllAdicCoefficients
import Functoriality.SmallRank.Assembly.UnitaryGroups.GaloisRepresentations
import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZero
import Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.Main
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.GaussSums
import Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.SymmetricForms
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.RationalStructure
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.StickelbergerCount
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.PolarisationForm
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.da IsobaricFrobeniusEigenvalues₂

theorem aiX (S : PolarisedDeformation.da.Sp) (hD : BaseChangeAndInduction.Desc) : AutomorphicInductionAlongTower := by
  intro l m _ K M _ _ ι e θ σ χ W m0 fK t N hmem hcos hθ hχc hχa hW hWr reg
  have h : K ≤ M := hu.le_of_fieldTower₂ t
  have uχ := hχc.1
  obtain ⟨T, J⟩ := exists_isAI_of_tower S t h N {cf χ one_pos} (unit_one uχ)
  have R := reps_inv hmem hcos
  have bc := J.wbc N R
  have card : Multiset.card T = 1 := by
    refine AutomorphyLifting.CuspidalInductionTower.card_one S hD (cf χ one_pos) (unit_one uχ) t h N (fun φ => ?_) T J.u J.ai
    obtain ⟨_, -⟩ := fd_cm M (ke.fieldTower_isUnramifiedCMField_and_le t fK).1
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC K Φ = φ := RingHom.ext hΦ
    rw [← e1, sum_emb h hmem hcos]
    have e2 : ∀ j, BaseChangeAndInduction.isobaricInfinitesimalCharacter {cf χ one_pos} (rsC M (Φ.comp (σ j : Qb →+* Qb))) =
        χ.inf (rsC M (Φ.comp (σ j : Qb →+* Qb))) := fun j => Multiset.singleton_bind _ _
    simp_rw [e2]
    exact reg Φ
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 card
  have rk : b.rk = m := by
    have := ((S.wops K M h {b} {b} _ 0).2 bc).2.1
    have e1 : AutomorphicTensorProduct.rank ({b} : Isob K) = b.rk := by simp [AutomorphicTensorProduct.rank]
    rw [← e1, ← this, AutomorphicTensorProduct.rank, multiset_map_finset_sum₂₃, Multiset.sum_sum]
    simp [cjI]
  obtain ⟨⟨m', π⟩, hm⟩ := b
  change m' = m at rk
  subst rk
  have uπ : π.Unitary := J.u _ (Multiset.mem_singleton_self _)
  have a1 : AutomorphyLifting.E.IsAttachedHalfExponent π ι e W := by
    have f := frE S N hmem hcos hW hWr hχa J.ai bc
    have eT : scaledIsobaricFrobeniusEigenvalues {cf π hm} e = AutomorphyLifting.E.HalfExponentBaseChange.tF π e := funext fun P => by
      by_cases hP : P.IsMaximal
      · rw [scaledIsobaricFrobeniusEigenvalues, AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_pos hP, dif_pos hP, ka.satake_isobaric_singleton]
      · rw [scaledIsobaricFrobeniusEigenvalues, AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_neg hP, dif_neg hP]
    exact AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.2 ⟨hWr, ka.sph_AE π, eT ▸ f⟩
  refine ⟨π, uπ, ?_, a1, fun φ => ?_, fun P hP hI H => ⟨hP, J.sph P hP hI (fun g hg Q hQ e' π' m => ?_) _ (Multiset.mem_singleton_self _)⟩⟩
  · obtain ⟨_, -⟩ := fd_cm K fK
    obtain ⟨-, _, hκ⟩ := hχc
    obtain ⟨c, hc⟩ := ke.conj_ex
    obtain ⟨-, -, d, -, cj⟩ := (S.wops K M h _ 0 _ 0).1 J.ai
    have := cj (IsCMField.complexConj K).toRingEquiv (IsCMField.complexConj M).toRingEquiv fun x => Subtype.ext
      ((AutomorphicRepresentationsGL.La.cc_eq hc _).trans (AutomorphicRepresentationsGL.La.cc_eq hc x).symm)
    have e' : cjI (IsCMField.complexConj M).toRingEquiv {cf χ one_pos} = AutomorphicTensorProduct.dualI {cf χ one_pos} :=
      congrArg (fun x => ({cf x one_pos} : Isob M)) hκ
    exact ⟨uπ, inferInstance, cusp_eq_of_isobaric_singleton_eq (hn := hm) (isWeakInduction_unique₂ S (unitary_isobaricConj _ (unit_one (hn := hm) uπ))
      (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (unit_one (hn := hm) uπ)) (e' ▸ this) d)⟩
  · have := J.inf (rsC K φ)
    rw [sum_emb h hmem hcos] at this
    exact ((Multiset.singleton_bind _ _).symm.trans this).trans (Finset.sum_congr rfl fun j _ => Multiset.singleton_bind _ _)
  · subst e'
    rw [Multiset.mem_singleton.1 m]
    exact (H g hg).2

end DworkFamily.AutomorphicInductionAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation DworkFamily DworkFamily.CyclotomicCyclicStep DworkFamily.F.RootOfUnityExponent
set_option linter.unusedSectionVars false
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

theorem cyclotomic_pow_mul_twist_mul_conj_eq_one {jl : Qb →+* Ql l} (J : Jac l jl) (par : IsDworkParameterAnyRank N n u) (hN : 1 < N) (hlN : ¬ l ∣ N)
    (hK0 : K0 N n u ≤ K) (fM : Fd (K ⊔ cyc N)) {t : Qb} (htK : t ∈ kp K) (t0 : t ≠ 0)
    {θ χ : G → (Ol l)ˣ} {b e : ZMod N} (hb : MemPowersMod N n u (-b)) (hθ : IsRep (Gal (K ⊔ cyc N)) (c1 θ))
    (hform : ∀ γ : Qb, γ ^ N = t → ∀ g ∈ Gal (K ⊔ cyc N), ((θ g : Ol l) : Ql l) =
        ((J.th N N (fun i => lab N n u (i.val : ZMod N) + b) g : Ol l) : Ql l) * jl (g γ / γ) ^ e.val)
    (hχd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) :
    ∀ s ∈ Gal (kp (K ⊔ cyc N)), s ∉ Gal (K ⊔ cyc N) → ∀ g ∈ Gal (K ⊔ cyc N),
      eps l g ^ AutomorphyLifting.E.hf n * ((((θ g * χ g : (Ol l)ˣ) : Ol l) : Ql l) *
        (((θ (s * g * s⁻¹) * χ (s * g * s⁻¹) : (Ol l)ˣ) : Ol l) : Ql l)) = 1 := by
  intro s hs hsM g hg
  set a : Fin N → ZMod N := fun i => lab N n u (i.val : ZMod N) + b with ha
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  have hθh := hi.c1_hom hθ
  obtain ⟨c, hc⟩ := hu.conj_ex
  have hcM : c ∉ Gal (K ⊔ cyc N) := fM.1.cx c hc
  have hcp : c ∈ Gal (kp (K ⊔ cyc N)) := hu.conj_mem hc
  have hm : s * c ∈ Gal (K ⊔ cyc N) := fM.1.two s hs c hcp hsM hcM
  have ci : c⁻¹ = c := hf.conj_inv hc
  have hy : c * g * c⁻¹ ∈ Gal (K ⊔ cyc N) := by
    have := hf.inv_conj_mem_gal_of_fd fM (inv_mem hcp) hg
    simpa using this
  have e1 : s * g * s⁻¹ = (s * c) * (c * g * c⁻¹) * (s * c)⁻¹ := by
    have : c * c = 1 := hf.conj_sq hc
    rw [ci]
    simp only [mul_inv_rev, ci, mul_assoc]
    rw [← mul_assoc c c, this, one_mul, ← mul_assoc c c, this, one_mul]
  have hgc : g ∈ Gal (cyc N) := Gal_sup_le_right hg
  have hgK : g ∈ Gal K := Gal_sup_le_left hg
  have tK : t ∈ K := (inf_le_left : kp K ≤ K) htK
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq t (zero_lt_one.trans hN)
  obtain ⟨k1, hz⟩ := kummerCocycle_conj_eq_inv (zero_lt_one.trans hN) hc (hf.mem_maximalRealSubfield_iff₂.1 htK).2 t0 hγ (mem_Gal.1 hgK t tK) hgc
  have hsK : s ∉ Gal K := fun h => hsM (DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.key_fd par hN hK0 hs h)
  have hχ := hχd s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs) hsK g hgK
  have h2 : 2 ≤ N := hN
  have d := J.dual N N a (zero_lt_one.trans hN) hlN h2 (fun i => DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_ne par hb _) (DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_sum par b) g hgc
  have cj := J.conj N N a (zero_lt_one.trans hN) hlN h2 (fun i => DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_ne par hb _) (DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant.a_sum par b) c hc g hgc
  rw [cj] at d
  have hsθ : θ (s * g * s⁻¹) = θ (c * g * c⁻¹) := by rw [e1]; exact hom_conj hθh hm hy
  have f1 := hform γ hγ g hg
  have f2 := hform γ hγ _ hy
  rw [k1] at f2
  have z0 : jl (g γ / γ) ≠ 0 := by
    intro e0
    have := congrArg jl hz
    rw [map_pow, e0, zero_pow (zero_lt_one.trans hN).ne', map_one] at this
    exact zero_ne_one this
  have hnN : n + 1 ≤ N := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.n_lt par
  rw [show AutomorphyLifting.E.hf n = ((n - 1 : ℕ) : ℤ) from rfl, zpow_natCast, hsθ]
  have n0 := par.np.pos
  have e3 : N - 2 = (n - 1) + (N - n - 1) := by omega
  rw [e3, pow_add] at d
  have hk : (jl (g γ / γ)) ^ e.val * (jl (g γ / γ)⁻¹) ^ e.val = 1 := by
    rw [map_inv₀, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ z0)]
  simp only [Units.val_mul, MulMemClass.coe_mul] at *
  rw [f1, f2]
  generalize ((J.th N N a g : Ol l) : Ql l) = T at d ⊢
  generalize ((J.th N N a (c * g * c⁻¹) : Ol l) : Ql l) = T' at d ⊢
  generalize jl (g γ / γ) ^ e.val = A at hk ⊢
  generalize jl (g γ / γ)⁻¹ ^ e.val = B at hk ⊢
  generalize ((χ g : Ol l) : Ql l) = X at hχ ⊢
  generalize ((χ (s * g * s⁻¹) : Ol l) : Ql l) = Y at hχ ⊢
  generalize eps l g ^ (n - 1) = E1 at d ⊢
  generalize eps l g ^ (N - n - 1) = E2 at d hχ
  linear_combination (E1 * T * T' * A * B) * hχ + (E1 * T * T' * E2) * hk + d


end DworkFamily.AutomorphicInductionAllRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace InducedWeightRegularity
lemma apX (n : ℕ) (hn : 0 < n) :
    (Finset.univ.val.map fun i : Fin n => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (((i : ℕ) : ℤ) : ℂ)) = apM n 1 := by
  rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map, apM, ← PolarisedDeformation.mh1.fin_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have := j.2
  simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
  push_cast [AutomorphyLifting.E.hf, Nat.cast_sub (show j.val + 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)]
  ring

lemma nodupX (n : ℕ) (c : ℂ) : (Finset.univ.val.map fun i : Fin n => c - (((i : ℕ) : ℤ) : ℂ)).Nodup :=
  Multiset.Nodup.map (fun a b h => Fin.ext (by exact_mod_cast (sub_right_injective h))) Finset.univ.nodup
end InducedWeightRegularity
open InducedWeightRegularity

theorem seedX_of' (twr : CyclotomicPrimeCyclicTower) (che : ChE) (aix : AutomorphicInductionAlongTower) (hAtE : AutomorphyLifting.E.At)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : DworkFamily.FontaineMazurAllRanks.SeedX := by
  intro N n u l _ jl ιl Jl Fl K _ c χ σ par hlN fd hK0 hc hc0 hχ hχd hloc hσ hσ0' hram hae irr
  have n0 : 0 < n := par.np.pos
  have hσ0 : σ ⟨0, n0⟩ = 1 := hσ0' _ rfl
  have hN : 1 < N := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.one_lt par
  have hcK : c ∈ K := (show kp K ≤ K from inf_le_left) hc
  have fdK : FiniteDimensional ℚ K := inferInstance
  have hσK : ∀ i, σ i ∈ Gal K := fun i => (hσ i).1
  obtain ⟨θ, b, e, hb, -, hθ, hform, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have fM : Fd (K ⊔ cyc N) := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.fd_M par hN fd hK0
  have : NumberField (K ⊔ cyc N : Fld) := hu.nf fM
  have fdM : FiniteDimensional ℚ (K ⊔ cyc N : Fld) := inferInstance
  have hMK : Gal (K ⊔ cyc N) ≤ Gal K := Gal_sup_le_left
  have hcn : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_sup_le_right
  set ϕ : G → (Ol l)ˣ := fun g => θ g * χ g with hϕd
  have hϕ : IsRep (Gal (K ⊔ cyc N)) (c1 ϕ) := CyclotomicCyclicStep.rep_mul hMK hθ hχ
  have hϕh := hi.c1_hom hϕ
  have hχh := hi.c1_hom hχ
  have cos := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.cos_M par hN hK0 hσ
  obtain ⟨W₁, I1, hW₁⟩ := hi.ind_ex hσK cos hϕ
  have iso : Iso (Gal K) W₁ (TensorProductLifting.tw (Fl.R c 0) χ) := CyclotomicCyclicStep.iso_tw hχh hMK hσK hI I1 hX
  obtain ⟨tw, nor⟩ := twr N n u K par fd hK0 hram
  have hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j := fun i j h =>
    DworkFamily.F.RootOfUnityExponent.sig_inj hN par.ord (fun i => (hσ i).2) h
  have hdiag : ∀ g ∈ Gal (K ⊔ cyc N), W₁ g = TensorProductLifting.dg (CyclotomicCyclicStep.tch σ ϕ) g := fun g hg =>
    CyclotomicCyclicStep.W_diag hMK hcn hσK nor hinj I1 hg
  obtain ⟨w, hw1, hw2⟩ := CyclotomicCyclicStep.ht_data (hL l) (hT l) fdK fdM hMK n0 hσK hσ0 nor hϕ iso hdiag hloc
  obtain ⟨κ, κc, κa, κi, κl⟩ := che l (K ⊔ cyc N) ιl (AutomorphyLifting.E.hf n) ϕ w fM hϕ
    (cyclotomic_pow_mul_twist_mul_conj_eq_one Jl par hN hlN hK0 fM hc hc0 hb hθ hform hχd) fun P hP hl => (hw1 P hP hl).2
  have hκi : ∀ φ : Qb →+* ℂ, κ.inf (rsC (K ⊔ cyc N) φ) =
      {((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (w (ιl.symm.toRingHom.comp φ) : ℂ)} :=
    fun φ => by have := κi (ιl.symm.toRingHom.comp φ); rwa [hi.ring_symm] at this
  have key : ∀ φ : Qb →+* ℂ, ∑ j, κ.inf (rsC (K ⊔ cyc N) (φ.comp (σ j : Qb →+* Qb))) =
      Finset.univ.val.map fun i : Fin n => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (((i : ℕ) : ℤ) : ℂ) := fun φ => by
    simp_rw [hκi]
    rw [hi.sum_single']
    have h2 := hw2 (ιl.symm.toRingHom.comp φ)
    have h3 := congrArg (Multiset.map fun x : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (x : ℂ)) h2
    simp only [Multiset.map_map, Function.comp_def] at h3
    refine Eq.trans ?_ h3
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [RingHom.comp_assoc]
  have hr : IsRep (Gal K) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep K c 0 fdK hK0 hcK (zero_mem _) hc0 (by rw [zero_pow (by omega)]; exact hc0.symm)) (TensorProductLifting.isRep_diagonalCharacters_iff.1 hχ 0)
  have hW₁ : IsRep (Gal K) W₁ := hW₁
  obtain ⟨π, pu, pc, pa, pinf, psph⟩ := aix l n K (K ⊔ cyc N) ιl (AutomorphyLifting.E.hf n) ϕ σ κ W₁ n0 fd tw nor hσK cos hϕh
    κc κa I1 hW₁ fun φ => (key φ).symm ▸ nodupX n _
  have att : AutomorphyLifting.E.IsAttachedHalfExponent π ιl (AutomorphyLifting.E.hf n) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    ((hAtE l n K ιl π (AutomorphyLifting.E.hf n) W₁).2 n0 pu pa).2.2.2.2.1 _ hr (iso_gen iso)
  refine ⟨π, ⟨pc, ?_⟩, att, fun P hP hl => psph P hP (fun g hg => mem_Gal_sup.2 ⟨hg.2,
    DworkFamily.F.RootOfUnityExponent.inertia_le_gal_cyclotomic hP hN (DworkFamily.F.RootOfUnityExponent.nat_notin hP hl hlN) hg.1⟩) fun g hg => ?_⟩
  · refine (kb.weight_zero_iff_arith_progression_one π).2 fun ψ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb ψ
    have e1 : rsC K Φ = ψ := RingHom.ext hΦ
    rw [← e1, pinf Φ, key Φ, apX n n0]
  · have hQ : (g • P).IsMaximal := WeilDeligneTheory.max_smul g hP
    have hl' : (l : Zb) ∈ g • P := (hi.nat_smul_mem g l).2 hl
    exact κl _ hQ hl' (hw1 _ hQ hl').1

end DworkFamily.AutomorphicInductionAllRanks
end
end
section

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks

theorem seedX_of (S : PolarisedDeformation.da.Sp) (hD : BaseChangeAndInduction.Desc) (hAtE : AutomorphyLifting.E.At)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : DworkFamily.FontaineMazurAllRanks.SeedX :=
  seedX_of' cyclotomicPrimeCyclicTower_holds chE (aiX S hD) hAtE hL hT

end DworkFamily.AutomorphicInductionAllRanks
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open DworkFamily.X PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

namespace BrauerDataAnyRank
variable (b : BrauerDataAnyRank l n L Lp ι r μ)

def Φ (i : b.I) : G → ℂ := th ι (AutomorphyLifting.E.hf n) r * subgroupExtendByZero₃ fun g : Gal (b.E i) => ((b.c i g : ℂˣ) : ℂ)
end BrauerDataAnyRank
end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.CyclotomicTowerAnyRank
open PolarisedDeformation PolarisedDeformation.ke DworkFamily DworkFamily.SolubleExtensionTower DworkFamily.Q DworkFamily.Q.CyclotomicTowerComposite

theorem splitCyclotomicTower_aux : SplitCyclotomicTower := by
  intro k N n u fk hp _ hs
  have h1 : 1 < N := by have := hp.three; omega
  have hK := SolubleExtensionTower.K0_le_cyc N n u
  have f1 := fd_cyc (by omega : 0 < N)
  have fK : FiniteDimensional ℚ (K0 N n u) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hK).toLinearMap (IntermediateField.inclusion_injective hK)
  have hfd : ∀ L m : Fld, FieldTower₃ k L → m ≤ K0 N n u → Fd (L ⊔ m) := fun L m tL hm =>
    fd_sup_of_le_cyclotomic (fieldTower_isUnramifiedCMField_and_le tL fk).1 h1 (hm.trans hK) fun P hP hNP =>
      spl_of_tower tL (fieldTower_isUnramifiedCMField_and_le tL fk).1 (hs P hP hNP)
  have ram : ∀ P : Ideal Zb, P.IsMaximal → Spl k P ∨ Ine P ≤ Gal (K0 N n u) := fun P hP => by
    by_cases hNP : (N : Zb) ∈ P
    · exact Or.inl (hs P hP hNP)
    · exact Or.inr fun g hg => Gal_anti hK (F.RootOfUnityExponent.inertia_le_gal_cyclotomic hP h1 hNP hg)
  have nG : (Gal (K0 N n u)).Normal := ⟨fun g hg a => norm_cyc h1 hK a hg⟩
  have sol : SolStep ⊥ (K0 N n u) := ⟨bot_le, fK, inferInstance, Group.isSolvable_of_comm fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact Gal_anti hK (comm_cyc h1 (b : G) (a : G))⟩
  exact SolubleExtensionTower.tower_sup_of_solubleStep fk hfd ram _ ⊥ k rfl sol bot_le Relation.ReflTransGen.refl

end DworkFamily.FontaineMazurAllRanks.CyclotomicTowerAnyRank

namespace DworkFamily.FontaineMazurAllRanks
theorem splitCyclotomicTower_holds : SplitCyclotomicTower := CyclotomicTowerAnyRank.splitCyclotomicTower_aux
end DworkFamily.FontaineMazurAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily
namespace CyclotomicActionGenerator
open DworkFamily.Q.GaussPeriodGaloisAction

variable {n N : ℕ}

lemma cop_of_order {e u j : ℕ} (n0 : 0 < n) (heN : e ∣ N) (hu : orderOf (u : ZMod N) = n)
    (ho : orderOf ((u : ZMod e) ^ j) = n) : Nat.Coprime n j := by
  have h1 : (u : ZMod e) ^ n = 1 := by
    have := congrArg (ZMod.castHom heN (ZMod e)) (hu ▸ pow_orderOf_eq_one (u : ZMod N))
    rwa [map_pow, map_natCast, map_one] at this
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n j
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n j
  have d0 : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left _ n0
  have a0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · omega
    · exact h
  have h2 : ((u : ZMod e) ^ j) ^ a = 1 := by
    have : j * a = n * b := by
      apply Nat.eq_of_mul_eq_mul_left d0
      calc Nat.gcd n j * (j * a) = (Nat.gcd n j * a) * j := by ring
        _ = n * (Nat.gcd n j * b) := by rw [← ha, ← hb]
        _ = Nat.gcd n j * (n * b) := by ring
    rw [← pow_mul, this, pow_mul, h1, one_pow]
  have h3 : n ≤ a := Nat.le_of_dvd a0 (ho ▸ orderOf_dvd_of_pow_eq_one h2)
  have h4 : Nat.gcd n j ≤ 1 := by
    by_contra h
    have : 2 * a ≤ Nat.gcd n j * a := Nat.mul_le_mul_right _ (by omega)
    omega
  exact Nat.le_antisymm h4 d0

lemma exists_sig {K : Fld} {P : Ideal Zb} [hP : P.IsPrime] {u e : ℕ} (par : IsDworkParameterAnyRank N n u) (he : e.Prime) (heN : e ∣ N)
    (hK : K0 N n u ≤ K) (heP : (e : Zb) ∉ P) {φ : G} (hφ : IsFrob K P φ)
    (hq : orderOf (GaloisComparison.qq K P : ZMod e) = n) :
    ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have n0 : 0 < n := par.np.pos
  have N0 : 0 < N := by have := par.three; omega
  have : Fact e.Prime := ⟨he⟩
  have : NeZero e := ⟨he.ne_zero⟩
  obtain ⟨a, j, hj, ea, hact⟩ := act_K0 (u := u) N0 n0 (Gal_anti hK hφ.1)
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb e
  have hξN : ξ ^ N = 1 := by
    obtain ⟨m, rfl⟩ := heN
    rw [pow_mul, hξ.pow_eq_one, one_pow]
  have h1 : ξ ^ a = ξ ^ GaloisComparison.qq K P := by
    rw [← hact ξ hξN, FrobeniusMonomialShape.frob_root heP hφ hξ.pow_eq_one]
  have h2 : (a : ZMod e) = (GaloisComparison.qq K P : ZMod e) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (hξ.pow_inj (Nat.mod_lt _ he.pos) (Nat.mod_lt _ he.pos)
      (by rw [← pow_eq_pow_mod _ hξ.pow_eq_one, ← pow_eq_pow_mod _ hξ.pow_eq_one, h1]))
  have h3 : (a : ZMod e) = (u : ZMod e) ^ j := by
    have := congrArg (ZMod.castHom heN (ZMod e)) ea
    rwa [map_natCast, map_pow, map_natCast] at this
  have cop : Nat.Coprime n j := cop_of_order n0 heN par.ord (by rw [← h3, h2, hq])
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm par.np.one_lt
  have hu : (u : ZMod N) ^ (j * m) = u := by
    rw [← pow_mod_orderOf, par.ord, hm.2, pow_one]
  refine ⟨fun i => φ ^ (m * i.val), fun i => ⟨pow_mem hφ.1 _,
    FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast (b := a ^ (m * i.val)) ?_ fun z hz => pow_act hact hz _⟩⟩
  rw [Nat.cast_pow, ea, ← pow_mul, ← mul_assoc, pow_mul, hu]

end CyclotomicActionGenerator

theorem bigWeX : DworkBigImageWeight := by
  intro N n u l e _ jl ιl Jl Fl K _ c χ D par he heN hlN hl fd hK0 hc hc0 dv hD hTy hχ hDec
  obtain ⟨P, hPD⟩ := hD
  obtain ⟨tp, tJ, tl, hP, hlP, ϑ, T, tc, hto, tI⟩ := hTy P hPD
  have n0 : 0 < n := par.np.pos
  have N0 : 0 < N := by have := par.three; omega
  have hcK : c ∈ K := (show kp K ≤ K from inf_le_left) hc
  have fdK : FiniteDimensional ℚ K := inferInstance
  have := hP
  have heP : (e : Zb) ∉ P := fun h =>
    he.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc (ha.prime_dvd_residue_card fdK hP he h))
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨σ, hσ⟩ := CyclotomicActionGenerator.exists_sig par he heN hK0 heP hφ hto
  obtain ⟨θ, b, e', -, -, -, -, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j := fun i j h =>
    DworkFamily.Q.GaussPeriodGaloisAction.sig_inj N0 par.ord (fun i => (hσ i).2) h
  have hcn : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_sup_le_right
  have hN0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow N0.ne']; exact hc0.symm
  have hr : IsRep (Gal K) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep K c 0 fdK hK0 hcK (zero_mem _) hc0 hN0) (TensorProductLifting.isRep_diagonalCharacters_iff.1 hχ 0)
  have hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) τ :=
    fun g hg => by
      obtain ⟨τ, h⟩ := FrobeniusMonomialShape.perm_col hcn hinj hI hg
      exact ⟨τ, fun i j hij => by rw [FrobeniusMonomialShape.mono_tw hX χ hg, h i j hij]; simp⟩
  have hun : UnramIn l K := fun Q hQ hlQ => (Ine_le_Dec Q).trans (hDec Q hQ hlQ)
  have lN : Nat.Coprime l N := by
    have h1 : Nat.gcd l N = Nat.gcd 1 N := hlN.gcd_eq
    simpa using h1
  have hIl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q,
      LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) 1 :=
    fun Q hQ hlQ g hg i j hij => by
      have gK : g ∈ Gal K := hun Q hQ hlQ hg
      have gc : g ∈ Gal (cyc N) := TotallyRealModularity.P.T.unram_cyc' N0 lN Q hQ hlQ hg
      rw [FrobeniusMonomialShape.mono_tw hX χ gK, FrobeniusMonomialShape.diag_cyc hcn hinj hI gK gc i j (by simpa using hij)]
      simp
  have ml : n < l := by omega
  obtain ⟨g0, hg0, hg0o⟩ := T.2.2.2
  have irr := ha.residual_irreducible_of_monomial_inertia ha.cycTot fdK hr tp tl.symm (ha.lt_of_primeOrderBound_lt tJ) (by omega) hP hlP T tc hto tI
    hg0 hg0o hφ hun hY hIl
  exact ha.big_of (fun h => by omega) irr (ha.as_of_mono fdK hr ml n0 hY irr)

end DworkFamily.FontaineMazurAllRanks

end
end
