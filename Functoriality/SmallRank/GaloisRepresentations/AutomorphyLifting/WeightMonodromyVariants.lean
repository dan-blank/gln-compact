import Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.MonodromyLifting
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FrobeniusData
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.SelfDualUnitary
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Functoriality.SmallRank.PadicGroups.UnitaryGeneric.ExponentBound
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main
import Functoriality.SmallRank.GaloisRepresentations.Polarisable.Twists
import Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralTensorProduct
import Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.GaleRyser
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyReal
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.StatementComparison
import Functoriality.SmallRank.GroupTheory.Adequacy.TruncatedExpLog
import Functoriality.SmallRank.GroupTheory.Adequacy.Defs
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GroupTheory.Adequacy.PolynomialTranslations
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

namespace JordanTypePartSums
open Finset Module

theorem sum_map_parameterJordanType {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) (h : ℕ → ℕ) :
    ((parameterJordanType φ).map h).sum = (φ.map fun a => ⌊(a.1.1.1 1).re⌋₊ * h (a.1.2 + 1)).sum := by
  unfold parameterJordanType
  rw [Multiset.map_bind, Multiset.sum_bind]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [Multiset.map_replicate, Multiset.sum_replicate]

theorem multiset_sum_map_finset_sum₂ {α : Type} (s : Finset ℕ) (f : ℕ → Multiset α) (F : α → ℕ) :
    ((∑ j ∈ s, f j).map F).sum = ∑ j ∈ s, ((f j).map F).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]

theorem dim_prim {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) :
    ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum +
      finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1)) = finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) := by
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  obtain ⟨m, hB⟩ := WeilDeligneTheory.P.isSmoothCharacterBounded_prim V j
  have h1 := congrFun (hB.dec hW) 1
  rw [WeilDeligneTheory.multiset_map_sum_apply₃] at h1
  have nr : ∀ s, WeilDeligneTheory.nrm x.k x.P s 1 = 1 := fun s => by simp [WeilDeligneTheory.nrm, WeilDeligneTheory.deg_one hW]
  have dimc : ∀ c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P, ∃ d : ℕ, c.1 1 = d :=
    fun c => let ⟨d, _, h⟩ := c.isB (b := False); ⟨d, h.one⟩
  have h2 : ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ((⌊(c.1.1 1).re⌋₊ : ℕ) : ℂ)).sum = V.prim j 1 := by
    rw [← h1]
    congr 1
    refine Multiset.map_congr rfl fun c _ => ?_
    obtain ⟨d, hd⟩ := dimc c.1
    simp [hd, nr]
  have h3 : V.prim j 1 = (finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) : ℂ) -
      finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1)) := by
    have := WeilDeligneTheory.P.prim_eq V j 1
    simp only [OneMemClass.coe_one, map_one] at this
    rw [this, WeilDeligneTheory.P.pr, show WeilDeligneTheory.P.L (1 : Matrix (Fin n) (Fin n) ℂ) = 1 from Matrix.mulVecLin_one,
      WeilDeligneTheory.P.EquivariantJordanDecomposition.traceOn_one, WeilDeligneTheory.P.EquivariantJordanDecomposition.traceOn_one]
  have h4 : ((((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum : ℕ) : ℂ) +
      (finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1)) : ℂ) = finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    simp only [Function.comp_def]
    rw [h2, h3]; ring
  exact_mod_cast h4

theorem rank_formula {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (J : ℕ) :
    ((parameterJordanType V.par).map fun m => min m J).sum + (V.N ^ J).rank = n := by
  have A : ((parameterJordanType V.par).map fun m => min m J).sum = ∑ j ∈ range n,
      ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum * min (j + 1) J := by
    refine (sum_map_parameterJordanType (x := x) V.par _).trans ?_
    refine (multiset_sum_map_finset_sum₂ (α := (WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ) (range n) _ _).trans ?_
    refine sum_congr rfl fun j _ => ?_
    refine (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans ?_
    exact Multiset.sum_map_mul_right (s := WeilDeligneTheory.dec x.k x.P (V.prim j))
      (f := fun c => ⌊(c.1.1 1).re⌋₊) (a := min (j + 1) J)
  rw [A]
  have key := comb n (fun j => ((WeilDeligneTheory.dec x.k x.P (V.prim j)).map fun c => ⌊(c.1.1 1).re⌋₊).sum)
    (fun j => finrank ℂ (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j)) (fun j => finrank ℂ (LinearMap.range (WeilDeligneTheory.P.L V.N ^ j)))
    (dim_prim V) (fun j => finrank_ker_inf_range_pow_add_finrank_range_pow_succ (WeilDeligneTheory.P.L V.N) j) (by simp [WeilDeligneTheory.P.N_pow V]) J
  have r0 : finrank ℂ (LinearMap.range (WeilDeligneTheory.P.L V.N ^ 0)) = n := by
    rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, Module.finrank_fin_fun]
  have rJ : (V.N ^ J).rank = finrank ℂ (LinearMap.range (WeilDeligneTheory.P.L V.N ^ J)) := by
    rw [Matrix.rank, ← WeilDeligneTheory.P.L_pow]
  rw [rJ]
  exact key.trans r0

theorem zero_not_mem {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : 0 ∉ parameterJordanType φ := by
  unfold parameterJordanType
  simp only [Multiset.mem_bind, not_exists, not_and]
  intro a _ h
  exact absurd (Multiset.eq_of_mem_replicate h) (by omega)

theorem sum_parameterJordanType_eq_rank {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : (parameterJordanType V.par).sum = n := by
  have := sum_map_parameterJordanType (x := x) V.par id
  rw [Multiset.map_id] at this
  rw [this]
  exact WeilDeligneTheory.P.par_dim V

end JordanTypePartSums
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

namespace JordanTypePartSums

theorem exists_t {l : ℕ} [Fact l.Prime] (x : WeilDeligneTheory.Pt) (t : G → Ql l) (ht : WeilDeligneTheory.IsTameInertiaHom x.k x.P t) (M : Fld)
    [FiniteDimensional ℚ M] : ∃ σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, σ ∈ Gal M ∧ t σ ≠ 0 := by
  obtain ⟨tadd, -, a, ha, hta⟩ := ht
  have W : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  let y : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP (x.k ⊔ M) inferInstance x.P x.max
  have hle : x.IsLocalExtension y := ⟨le_sup_left, rfl⟩
  obtain ⟨-, f, -, -, -, hfin, hidx⟩ := W.sub x y hle
  have h0 : (y.W).relIndex x.W ≠ 0 := hfin.index_ne_zero
  rw [hidx] at h0
  have h1 : (WeilDeligneTheory.LocalInertiaGroup y.k y.P).relIndex (WeilDeligneTheory.LocalInertiaGroup x.k x.P) ≠ 0 := fun e => h0 (by rw [e, zero_mul])
  obtain ⟨m, hm0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h1 ha
  obtain ⟨hmy, hmx⟩ := Subgroup.mem_inf.1 hm
  have hG : a ^ m ∈ Gal (x.k ⊔ M) := (Subgroup.mem_inf.1 hmy).2
  rw [Gal_sup] at hG
  have tp : ∀ k : ℕ, t (a ^ (k + 1)) = ((k + 1 : ℕ) : Ql l) * t a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, tadd _ (Subgroup.pow_mem _ ha _) _ ha, ih]
      push_cast; ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨a ^ (k + 1), hmx, (Subgroup.mem_inf.1 hG).2, ?_⟩
  rw [tp k]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hta

end JordanTypePartSums

theorem galoisJordanTypeDominance_holds : GaloisJordanTypeDominance := by
  intro l n _ K _ ι r P hP hl hr
  have W : WeilDeligneTheory.T.Weil := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1
  set x := pt K P hP with hx
  have hrep : IsRep x.D r := hr.mono fun g hg => (Subgroup.mem_inf.1 hg).2
  have hV : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P (fun g => (gen r g).val) (WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val) :=
    AutomorphicRepresentationsGL.Wf.wd_spec hl (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep)
  set V := WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val
  have eT : localWeilDeligneParameter K P hP ι r = (V.map ι.toRingHom).par := rfl
  rw [eT]
  refine ⟨JordanTypePartSums.zero_not_mem _, JordanTypePartSums.sum_parameterJordanType_eq_rank _, fun s b hb hsum => ?_⟩
  have RF : ∀ J, ((parameterJordanType (V.map ι.toRingHom).par).map fun m => min m J).sum + (V.N ^ J).rank = n := by
    intro J
    have := JordanTypePartSums.rank_formula (V.map ι.toRingHom) J
    rwa [show (V.map ι.toRingHom).N ^ J = (V.N ^ J).map ι.toRingHom from
      (map_pow ι.toRingHom.mapMatrix V.N J).symm, JordanTypePartSums.rank_map_eq] at this
  obtain ⟨F, t, -, ht, hw⟩ := hV
  obtain ⟨N₀, fd₀, hN₀⟩ := V.smooth
  have U : ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, σ ∈ Gal N₀ → (gen r σ).val = IsNilpotent.exp (t σ • V.N) := by
    intro σ hσ hσ0
    have := hw 0 σ hσ ⟨σ, (W.le x).1 hσ⟩ (by simp)
    rw [hN₀ ⟨σ, (W.le x).1 hσ⟩ hσ hσ0, one_mul] at this
    exact this
  have bI : ∀ I : Finset (Fin s), ∑ j ∈ I, b j ≤ n := fun I =>
    hsum ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  constructor
  · rintro ⟨N, fdN, hN⟩ I
    obtain ⟨σ, hσ, hσM, htσ⟩ := JordanTypePartSums.exists_t x t ht (N ⊔ N₀)
    rw [Gal_sup] at hσM
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hσM
    have hty := hN σ (Subgroup.mem_inf.2 ⟨hσ, h1⟩)
    rw [PolarisedDeformation.mt1.jordanTypeEquations_iff, U σ hσ h2] at hty
    have e1 := hty.2 I
    rw [(JordanTypePartSums.exp_rank V.nil (t σ) I.card).2 htσ] at e1
    have e2 := RF I.card
    have e3 := bI I
    omega
  · intro hD
    refine ⟨N₀, fd₀, fun g hg => ?_⟩
    obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
    rw [PolarisedDeformation.mt1.jordanTypeEquations_iff, U g hg1 hg2, hsum]
    refine ⟨JordanTypePartSums.exp_charpoly V.nil (t g), fun I => ?_⟩
    have e1 := (JordanTypePartSums.exp_rank V.nil (t g) I.card).1
    have e2 := RF I.card
    have e3 := hD I
    have e4 := bI I
    omega

end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace JordanTypeOfParameter
theorem htMain : AutomorphicRepresentationsGL.LocalLanglandsGL := LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
theorem isRec (x : WeilDeligneTheory.Pt) : AutomorphicRepresentationsGL.IsRec x (AutomorphicRepresentationsGL.rec' x) := (LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 x
theorem parameterJordanType_finset_sum {x : WeilDeligneTheory.Pt} {ι : Type} (s : Finset ι) (F : ι → WeilDeligneTheory.Par x) : parameterJordanType (∑ i ∈ s, F i) = ∑ i ∈ s, parameterJordanType (F i) :=
  PolarisedDeformation.da.multiset_bind_finset_sum₄ s F _
theorem parameterJordanType_singleton {x : WeilDeligneTheory.Pt} (a : WeilDeligneTheory.IrrF x × ℝ) :
    parameterJordanType ({a} : WeilDeligneTheory.Par x) = Multiset.replicate ⌊(a.1.1.1 1).re⌋₊ (a.1.2 + 1) :=
  Multiset.singleton_bind _ _
theorem parameterJordanType_twist {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) {z : ℂ} (hz : z.im = 0) : parameterJordanType (AutomorphicRepresentationsGL.Lc.twP z φ) = parameterJordanType φ := by
  simp only [parameterJordanType, AutomorphicRepresentationsGL.Lc.twP, Multiset.bind_map]
  exact Multiset.bind_congr fun a _ => by simp only [AutomorphicRepresentationsGL.Lc.tw1, hz, AutomorphicRepresentationsGL.Lc.twistIrr_zero]
theorem parameterJordanType_unlinked_segments (x : WeilDeligneTheory.Pt) {n r : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} {l : Fin r → ℕ} (g : ρ.Good)
    (s : AutomorphicTensorProduct.HasUnlinkedSegmentLengths ρ l) (f : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw x.v n)) : parameterJordanType (AutomorphicRepresentationsGL.rec' x _ ρ) = Finset.univ.val.map l := by
  obtain ⟨β, π, Δ, e, q, u, i, hl⟩ := s
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup] at f
  have W := LocalCoefficients.wlf
  have P := htMain
  have R := isRec x
  have K := (AutomorphicTensorProduct.ParahoricSubgroups.key (x := x) q (AutomorphicTensorProduct.ParahoricSubgroups.fix_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.sy i) f)).2.1
  choose a t r using fun i => AutomorphicRepresentationsGL.Lt.sc_rec P (Δ i)
  have u := (AutomorphicRepresentationsGL.Lt.not_linked_iff_unlinked W P (a := fun i => ((a i, (Δ i).k), t i)) fun i => ⟨rfl, r i⟩).1 u
  have gi := fun i => AutomorphicRepresentationsGL.Lt.good_fin (q i).2.1
  have ri : ∀ i, AutomorphicRepresentationsGL.rec' x _ (π i) = {((a i, (Δ i).k), t i)} := fun i =>
    (AutomorphicRepresentationsGL.Red.rec_reidx P _ (gi i)).symm.trans (AutomorphicRepresentationsGL.Lt.seg_rec P (q i) (r i))
  obtain ⟨i1, i2⟩ := i
  have h : AutomorphicRepresentationsGL.rec' x _ ρ = ∑ i, {((a i, (Δ i).k), t i)} :=
    R.lang n β π _ ρ (fun i => ⟨gi i, ri i⟩) (fun i j _ => u _ (by simp; exact ⟨i, ⟨rfl, rfl⟩, rfl⟩) _ (by simp; exact ⟨j, ⟨rfl, rfl⟩, rfl⟩)) g
      (AutomorphicComparison.quo_of _ i1.toLinearMap i1.surjective i2)
  have d : ∀ i, ⌊((a i).1 1).re⌋₊ = 1 := fun i => by
    have h1 := R.dim _ (π i) (gi i)
    rw [ri i, K i] at h1
    simp only [SymmetricPowerDeduction.Loc.parameterDim, WeilDeligneTheory.locOf, Multiset.map_singleton, Multiset.sum_singleton] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (h1.trans (one_mul _).symm)
  rw [h, parameterJordanType_finset_sum]
  simp only [parameterJordanType_singleton, d, Multiset.replicate_one]
  rw [← AutomorphicComparison.sum_sing, ← e.sum_comp]
  simp only [hl]
end JordanTypeOfParameter
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace JordanTypeOfParameter
theorem parameterJordanType_global_eq_local {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal)
    (g : (π.loc (pt K P hP).v).Good) : parameterJordanType (recT π P hP) = parameterJordanType (AutomorphicRepresentationsGL.rec' (pt K P hP) _ (π.loc (pt K P hP).v)) := by
  rw [recT, AutomorphicRepresentationsGL.Red.rec_tw LocalCoefficients.wlf htMain g]
  exact parameterJordanType_twist _ (by simp)
end JordanTypeOfParameter
end AutomorphyLifting.MonodromyCompatibility
end
end
