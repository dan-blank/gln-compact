import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CoefficientField
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.UnramifiedFamily
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.WeightTilings
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ParallelWeight
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SubgroupsNormalizedBySL2
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Main
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Polarization
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineComponents
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugationTransport
import Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HarrisIrreducibility
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.BrauerDataLemmas
import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TraceLimits
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ConjugateSelfDualForm
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateCharacters
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.UnipotentTameInertia
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.EvenCharacter
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Main
import Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
import Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (Pol FieldTower₃ tn kp CM)
open PolarisedDeformation.mk1 (cs tensor_cj_left isLift_tensor lift_iff trace_tensor_val cont_conj₂)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.H.f
variable {l n : ℕ} [Fact l.Prime]

lemma kill {E : Cf l} (A : CompleteNoetherianLocalAlgebra E) [IsDomain A.R] (l0 : (l : A.R) = 0) {o : OE E} (ho : rs E o = 0) :
    algebraMap (OE E) A.R o = 0 := by
  have hm : o ∈ maximalIdeal (OE E) := by
    by_contra z
    have u : IsUnit o := by simpa using z
    exact (u.map (rs E)).ne_zero ho
  have n1 := mem_lam.1 hm
  have lp : l.Prime := Fact.out
  have l0' : ((l : OE E) : Ql l) ≠ 0 := by simpa using lp.ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 l0') n1
  obtain ⟨c, hc⟩ := dvd_of_norm (a := (l : OE E)) (b := o ^ k) l0' (by simpa using hk.le)
  have := congrArg (algebraMap (OE E) A.R) hc
  rw [map_pow, map_mul, map_natCast, l0, zero_mul] at this
  exact IsNilpotent.eq_zero ⟨k, this⟩

end TotallyRealModularity.H.f
end
end
section
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
theorem ptV : PtV := localPointTameImplication_holds TotallyRealModularity.minEx SerreNebentypus.nebentypusInertiaDichotomy_holds _root_.TameTaylorWilesSystems.tameGal
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
end TotallyRealModularity.H
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace TotallyRealModularity.H.h
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.E (htx sw)
open PolarisedDeformation.mh1
variable {l m : ℕ} [Fact l.Prime]

lemma conj_mem {k : Fld} {P : Ideal Zb} {s g : G} (hs : s ∈ Gal k) (hg : g ∈ loc k (s • P)) :
    s⁻¹ * g * s ∈ loc k P :=
  ⟨mem_Dec_smul.1 hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hs) hg.2) hs⟩

end TotallyRealModularity.H.h
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf)
noncomputable section
namespace TotallyRealModularity.H.m
open G PrimeCyclicDescent CyclicDescentNormLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]
def cO (ι : Ql l ≃+* ℂ) : (Ol l)ˣ →* ℂˣ := Units.map (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))).toMonoidHom
def psi (ι : Ql l ≃+* ℂ) {θ : G → (Ol l)ˣ} (h : IsHom (Gal F) θ) : Gal F →* ℂˣ :=
  MonoidHom.mk' (fun g => cO ι (θ g)) fun a b => by
    show cO ι (θ (a * b)) = _
    rw [h a a.2 b b.2, map_mul]
end TotallyRealModularity.H.m
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek)
open TotallyRealModularity.PrimeFieldRepresentation (it det_invTranspose_mul_det eq_of_invTranspose_eq invTranspose_invTranspose₄ mp mp_inj io)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.H.p
variable {l : ℕ} [Fact l.Prime] {F : Fld} {e : ℕ → Fin 2 → Pt E₁} {ρ : Rep 2 ℤ_[l]}

theorem tr_rho (t : Tate F E₁ e ρ) {g : G} (hg : g ∈ Gal F) (hi : g ii = -ii) : (ρ g).val.trace = 0 := by
  obtain ⟨f, hf⟩ := ex_f EllipticTateModule.L.pm
  obtain ⟨hex, hid, hcomp, -⟩ := (ta l _).2 e t.1
  obtain ⟨M, hM, -⟩ := hex f
  let a := ga EllipticTateModule.L.pm g
  have m0 : Mx l e (0 : Pt E₁ →+ Pt E₁) 0 := fun n j => by simp
  have x := (hcomp a f _ M (t.2 g hg) hM).1
  have y := (hcomp f a M _ hM (t.2 g hg)).1
  have s1 : Mx l e ⇑(a.comp f + f.comp a) _ := (hcomp (a.comp f) (f.comp a) _ _ x y).2
  have h0 : a.comp f + f.comp a = 0 := by
    ext Q
    show act E₁ g (f Q) + f (act E₁ g Q) = 0
    rw [comm_m hf g hi Q, neg_add_cancel]
  rw [h0] at s1
  have c : (ρ g).val * M + M * (ρ g).val = 0 := (hex 0).unique s1 m0
  have x2 := (hcomp f f M M hM hM).1
  have s2 : Mx l e ⇑(f.comp f + AddMonoidHom.id (Pt E₁)) _ := (hcomp (f.comp f) (AddMonoidHom.id _) _ _ x2 hid).2
  have h1 : f.comp f + AddMonoidHom.id (Pt E₁) = 0 := by
    ext Q
    show f (f Q) + Q = 0
    rw [f_sq hf Q, neg_add_cancel]
  rw [h1] at s2
  have d : M * M + 1 = 0 := (hex 0).unique s2 m0
  set A := (ρ g).val with hA
  have d' : M * M = -1 := eq_neg_of_add_eq_zero_left d
  have c' : A * M = -(M * A) := eq_neg_of_add_eq_zero_left c
  have e1 : (M * A * M) = A := by
    rw [Matrix.mul_assoc, c', Matrix.mul_neg, ← Matrix.mul_assoc, d']; simp
  have e2 : (M * A * M).trace = -A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, d']; simp
  rw [e1] at e2
  have t2 : (2 : ℤ_[l]) * A.trace = 0 := by linear_combination e2
  exact (mul_eq_zero.1 t2).resolve_left two_ne_zero

theorem trace_mod_eq_zero_of_map_I_eq_neg (t : Tate F E₁ e ρ) {g : G} (hg : g ∈ Gal F) (hi : g ii = -ii) : (md ρ g).val.trace = 0 := by
  have h := tr_rho t hg hi
  rw [Matrix.trace_fin_two] at h ⊢
  have := congrArg (PadicInt.toZMod (p := l)) h
  simpa [md] using this

theorem torsionIso_and_central_of_trace_eq_zero (tF : TR F) (l2 : l ≠ 2) (r : Rep 2 (ZMod l)) (P : Ideal Zb) (φ : G) (hz : IsOpenKernelHom (Gal F) r)
    (hdet : ∀ g ∈ Gal F, (r g).val.det = eb l g) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h2 : (2 : Zb) ∉ P)
    (hU : Unram F P r) (hφ : IsFrob F P φ) (hr : (r φ).val.trace = 0)
    (hm : ∀ (e : ℕ → Fin 2 → Pt E₁) (ρ : Rep 2 ℤ_[l]), Tate F E₁ e ρ → (md ρ φ).val.trace = 0) :
    TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r := by
  have fF := tF.1
  have lp : l.Prime := Fact.out
  have o : IsEllipticCurveOver F E₁ := ovr F
  have hL := EllipticTateModule.li1 EllipticTateModule.ine
  have fzl : ∀ s : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) s → IsOpenKernelHom (loc F P) s := fun s h =>
    ⟨fun a ha b hb => h.1 a ha.2 b hb.2, let ⟨N, fN, hN⟩ := h.2; ⟨N, fN, fun g hg => hN g ⟨hg.1.2, hg.2⟩⟩⟩
  obtain ⟨-, -, -, tor, tat⟩ := EllipticTateModule.L.existenceProperty F E₁ o
  obtain ⟨a, ga⟩ := good F hP h2
  refine ⟨fun e ρ T => ?_, (hL l F P φ r r l2 fF hP hφ (fzl r hz) (fzl r hz) hU hU).2 hr⟩
  obtain ⟨hom, -, -, -⟩ := (tat l).2 e ρ T
  have fz : IsOpenKernelHom (Gal F) (md ρ) := ⟨TotallyRealModularity.SmoothingRotationAverages.isHom_modReduction hom, tf F E₁ l, (tor l lp.ne_zero).1,
    fun g hg => md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty o T hg.2⟩
  have un : Unram F P (md ρ) := fun g hg => by
    have := (EllipticTateModule.L.tateModuleGoodReduction₂ l F E₁ e ρ P a o T hP ga hl).1 g hg
    simp [md, this]
  have dm : (md ρ φ).val.det = eb l φ := TotallyRealModularity.SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T hφ.1
  have dr := hdet φ hφ.1
  have n0 : (md ρ φ).val.trace ^ 2 ≠ 4 * (md ρ φ).val.det := fun z => by
    rw [hm e ρ T, dm] at z
    have u : eb l φ ≠ 0 := (um l (ez l φ)).ne_zero
    have : (2 : ZMod l) * 2 * eb l φ = 0 := by linear_combination -z
    have h2' : (2 : ZMod l) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact mul_self_eq_zero.1 h
      · exact absurd h u
    have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h2'
    exact l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 l).1 this))
  exact (hL l F P φ (md ρ) r l2 fF hP hφ (fzl _ fz) (fzl r hz) un hU).1 (by rw [hm e ρ T, hr])
    (by rw [dm, dr]) (Or.inl n0)

theorem sl_r {H : Subgroup G} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)} {r : Rep 2 (ZMod l)}
    (hH : H ≤ Gal F) (lg : HasLargeImage₂ H ρb k₀ Y) (hρ : ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹)
    (s : GL (Fin 2) (ZMod l)) (hs : s.val.det = 1) : ∃ t ∈ H, r t = s := by
  have mem : ∀ x, io l x ∈ k₀ := fun x => by
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact natCast_mem k₀ _
  let j : ZMod l →+* k₀ := (io l).codRestrict k₀ mem
  have dj : (Matrix.GeneralLinearGroup.map j (it s)).val.det = 1 := by
    have a := TotallyRealModularity.PrimeFieldRepresentation.det_invTranspose_mul_det s
    rw [hs, mul_one] at a
    have : (Matrix.GeneralLinearGroup.map j (it s)).val.det = j (it s).val.det := (RingHom.map_det j _).symm
    rw [this, a, map_one]
  obtain ⟨g, hg, e⟩ := lg.sl _ dj
  refine ⟨g, hg, eq_of_invTranspose_eq (mp_inj ?_)⟩
  rw [hρ g (hH hg)] at e
  have e2 : Matrix.GeneralLinearGroup.map k₀.subtype (Matrix.GeneralLinearGroup.map j (it s)) = mp l (it s) :=
    Units.ext (by ext a b; rfl)
  rw [TotallyRealModularity.G.em, e2] at e
  exact mul_left_cancel (mul_right_cancel e)

theorem rel_eq {L : Fld} (hFL : F ≤ L) (h : ∀ g ∈ Gal F, ∃ x ∈ Gal L, x⁻¹ * g ∈ Gal (cyc l)) :
    (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) := by
  have nC : (Gal (cyc l)).Normal := ⟨fun n hn x => mem_Gal_cyc.2 fun z hz => by
    have u : (x⁻¹ z) ^ l = 1 := by rw [← map_pow, hz, map_one]
    show x (n (x⁻¹ z)) = z
    rw [mem_Gal_cyc.1 hn _ u]
    exact (by simp : (x * x⁻¹) z = z)⟩
  rw [← Subgroup.relIndex_sup_right (Gal L) (Gal (cyc l)), ← Subgroup.relIndex_sup_right (Gal F) (Gal (cyc l))]
  congr 1
  refine le_antisymm (sup_le_sup_right (Gal_anti hFL) _) (sup_le ?_ le_sup_right)
  intro g hg
  obtain ⟨x, hx, m⟩ := h g hg
  have := Subgroup.mul_mem_sup hx m
  simpa using this

theorem cyc_of {g : G} (h : modCyclotomicCharacter l g = 1) : g ∈ Gal (cyc l) := mem_Gal_cyc.2 fun z hz => by
  have e := modCyclotomicCharacter_spec₂ g hz
  rw [h] at e
  have lp : l.Prime := Fact.out
  have : Fact (1 < l) := ⟨lp.one_lt⟩
  simpa [ZMod.val_one] using e

theorem ex_gen (tF : TR F) : ∃ g₀ ∈ Gal F, g₀ ii = -ii ∧ ∀ g ∈ Gal F, ∃ k : ℤ, modCyclotomicCharacter l g = modCyclotomicCharacter l g₀ ^ k := by
  obtain ⟨⟨h, hh⟩, gh⟩ := IsCyclic.exists_generator (α := (Gal F).map (modCyclotomicCharacter l))
  have zp : ∀ g ∈ Gal F, ∃ k : ℤ, modCyclotomicCharacter l g = h ^ k := fun g hg => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (gh ⟨modCyclotomicCharacter l g, g, hg, rfl⟩)
    exact ⟨k, by simpa using (congrArg Subtype.val hk).symm⟩
  obtain ⟨g₁, h₁, rfl⟩ := hh
  by_cases i1 : g₁ ii = -ii
  · exact ⟨g₁, h₁, i1, zp⟩
  have i2 : g₁ ii = ii := (TotallyRealModularity.SmoothingRotationAverages.galois_ii_eq_or_eq_neg g₁).resolve_right i1
  obtain ⟨c, hc⟩ : ∃ c, IsComplexConjugation₄ c := by
    obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    exact ⟨c, φ, hc⟩
  have cF : c ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc
  have ci : c ii = -ii := by
    obtain ⟨φ, hφ⟩ := hc
    have a := hφ ii
    have s : φ ii ^ 2 = -1 := by rw [← map_pow, sqrtNegOne_sq, map_neg, map_one]
    have b : star (φ ii) = -φ ii := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (s.trans Complex.I_sq.symm)) with e | e <;> simp [e]
    rw [b, ← map_neg] at a
    exact φ.injective a
  obtain ⟨k, hk⟩ := zp c cF
  have m : g₁ ^ (-k) ∈ Gal (IntermediateField.adjoin ℚ {ii}) :=
    zpow_mem (mem_Gal_adjoin.2 i2) _
  have i3 : (g₁ ^ (-k)) ii = ii := mem_Gal_adjoin.1 m
  have f₁ : g₁ ^ (-k) ∈ Gal F := zpow_mem h₁ _
  refine ⟨g₁ * (c * g₁ ^ (-k)), mul_mem h₁ (mul_mem cF f₁), ?_, ?_⟩
  · simp only [AlgEquiv.mul_apply, i3, ci, map_neg, i2]
  · have : modCyclotomicCharacter l (g₁ * (c * g₁ ^ (-k))) = modCyclotomicCharacter l g₁ := by
      rw [map_mul, map_mul, hk, map_zpow, zpow_neg, mul_inv_cancel, mul_one]
    rw [this]; exact zp
end TotallyRealModularity.H.p
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open EllipticTateModule (IsOpenKernelHom IsEllipticCurveOver GoodAt Tate du md E₁ IsComplexConjugation₄ tf TorIso SplC Cen)
open EllipticTateModule.SolubleExtensionBadPlaces (md_eq_one_of_mem_gal_torsionField)
open EllipticTateModule.TeichmullerQuadraticTwisting (ii)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek ResidualPotentialAutomorphy LgK IntersectionSolubleTotallyReal)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.PrimeFieldRepresentation TotallyRealModularity.H.p
namespace TotallyRealModularity.H

theorem residualPotAutomorphyPrimeField_of_baseChange (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ym : EllipticTateModule.T.TwistedModularCurvePoint) (mf : ModularityTotallyRealSubfields) (kp : LgK) (sk : IntersectionSolubleTotallyReal) (se : CMCurveTorsionFieldSoluble) (ch : ChebotarevDegreeOne₂)
    (bx : BcX) (cu : CuspCM) : ResidualPotAutomorphyPrimeField₂ := by
  intro l _ F X ι ρb k₀ Y hl tF fX gX rs dt
  have lp : l.Prime := Fact.out
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨r, fz, dr, hρ⟩ := ex_r rs dt
  have sT := (se l F l2 tF).1
  obtain ⟨hr, Nr, fNr, kr⟩ := id fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup (fd_sup fX fF) (fd_sup sT.2.1 fNr))
  have FV : F ≤ V := (le_sup_right.trans le_sup_left).trans le
  have XV : X ≤ V := (le_sup_left.trans le_sup_left).trans le
  have TV : tf F E₁ l ≤ V := (le_sup_left.trans le_sup_right).trans le
  have kV : ∀ g ∈ Gal V, r g = 1 := fun g hg =>
    kr g ⟨Gal_anti FV hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨S₀, aS, cS⟩ := SolubleFieldChebotarev.exT ch (insert l (insert 2 ∅)) hr le_rfl FV TV fV kV
  have oF := EllipticTateModule.TeichmullerQuadraticTwisting.ovr F
  obtain ⟨g₀, g₀F, g₀i, g₀z⟩ := ex_gen (l := l) tF
  obtain ⟨P₁, φ₁, m₁, o₁, d₁, i₁, f₁, r₁, e₁⟩ : ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off (insert l (insert 2 ∅)) P ∧
      Dec P ≤ Gal F ∧ Ine P ≤ Gal V ∧ IsFrob F P φ ∧ (r φ).val.trace = 0 ∧ g₀⁻¹ * φ ∈ Gal (tf F E₁ l) := by
    let d := (r g₀).val.det
    have d0 : d ≠ 0 := (Matrix.isUnits_det_units (r g₀)).ne_zero
    let M : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, 0]
      (by simp [Matrix.det_fin_two_of, d0])
    have dM : M.val.det = d := by simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of]
    have tM : M.val.trace = 0 := by simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]
    have lgT := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.1 _ sT
    obtain ⟨t, tT, rt⟩ := sl_r (Gal_anti sT.1) lgT hρ ((r g₀)⁻¹ * M) (by
      rw [Units.val_mul, Matrix.det_mul, dM]
      have := Matrix.det_mul (r g₀)⁻¹.val (r g₀).val
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one] at this
      exact this.symm)
    have tF' : t ∈ Gal F := Gal_anti sT.1 tT
    obtain ⟨P, m, o, d', i, φ, f, e⟩ := ch F V FV fV (g₀ * t) (mul_mem g₀F tF') (insert l (insert 2 ∅))
    have rφ : r φ = M := by
      have h1 := hr φ f.1 _ (Gal_anti FV e)
      rw [mul_inv_cancel_left, kV _ e, mul_one, hr _ g₀F _ tF', rt, mul_inv_cancel_left] at h1
      exact h1.symm
    refine ⟨P, φ, m, o, d', i, f, by rw [rφ, tM], ?_⟩
    have c : t * (φ⁻¹ * (g₀ * t))⁻¹ = g₀⁻¹ * φ := by group
    rw [← c]
    exact mul_mem tT (inv_mem (Gal_anti TV e))
  have φ₁F : φ₁ ∈ Gal F := f₁.1
  have nF : NumberField F := { to_finiteDimensional := fF }
  have mdφ : ∀ (e : ℕ → Fin 2 → EllipticTateModule.Pt E₁) (ρ : Rep 2 ℤ_[l]), Tate F E₁ e ρ → md ρ φ₁ = md ρ g₀ := fun e ρ T => by
    obtain ⟨hom, -, -, -⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l).2 e ρ T
    have e1 : φ₁ = g₀ * (g₀⁻¹ * φ₁) := by group
    rw [e1, SmoothingRotationAverages.isHom_modReduction hom _ g₀F _ (Gal_anti sT.1 e₁), md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty oF T e₁, mul_one]
  obtain ⟨o₁a, o₁b⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o₁
  have h2₁ : (2 : Zb) ∉ P₁ := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o₁b).1
  have tc₁ := torsionIso_and_central_of_trace_eq_zero tF l2 r P₁ φ₁ fz dr m₁ o₁a h2₁ (fun g hg => kV g (i₁ hg.1)) f₁ r₁
    fun e ρ T => by rw [mdφ e ρ T]; exact trace_mod_eq_zero_of_map_I_eq_neg T g₀F g₀i
  obtain ⟨l₀, hl₀, h5, hne⟩ : ∃ l₀ : ℕ, Fact l₀.Prime ∧ 5 < l₀ ∧ l₀ ≠ l := by
    by_cases h : l = 7
    · exact ⟨11, ⟨by norm_num⟩, by norm_num, by omega⟩
    · exact ⟨7, ⟨by norm_num⟩, by norm_num, fun e => h e.symm⟩
  obtain ⟨e₀, ρ₀, T₀⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l₀).1
  have aS' : ∀ P ∈ insert P₁ S₀, P.IsMaximal ∧ Dec P ≤ Gal F ∧ IsEllipticCurveOver F E₁ ∧ (∃ a, GoodAt F E₁ P a) ∧
      TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r := fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact ⟨m₁, d₁, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F m₁ h2₁, tc₁⟩
    · have a := aS P hP
      obtain ⟨φ, f, c, hc, c1, c2⟩ := a.fr
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp a.off
      have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
      exact ⟨a.max, a.dec, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F a.max o3, (se l F l2 tF).2 r P φ c fz dr a.max o1 o3
        (fun g hg => kV g (a.ine hg.1)) f hc c1 c2⟩
  obtain ⟨F', A, hF', tF', oA, hP', -, iA⟩ := ym l₀ l F E₁ e₀ ρ₀ r (insert P₁ S₀) (fun _ => E₁) tF oF h5 (by omega) hne T₀ fz dr
    fun P hP => by
      obtain ⟨a1, -, a2, a3, a4⟩ := aS' P hP
      exact ⟨a1, a2, a3, .inl rfl, a4⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) hF' tF'
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K, E₀, gK, lK, bs, dL'⟩ := exists_galois_field_split_quadratic_compositum (S := insert P₁ S₀) tK' gK' fun P hP => ⟨(aS' P hP).1, dK' P fun x hx y hy =>
    (hP' P hP x hx).1 ⟨hy, SolubleFieldChebotarev.dec_smul gFF hx (aS' P hP).2.1 hy⟩⟩
  have dL : ∀ P ∈ S₀, Dec P ≤ Gal (K ⊔ E₀) := fun P hP => dL' P (Finset.mem_insert_of_mem hP)
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have tK := bs.1
  have nK : NumberField K := { to_finiteDimensional := tK.1 }
  have := tK.2
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have gL : GalOver F (K ⊔ E₀) := ⟨gK.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨gK.2 g hg h (mem_Gal_sup.1 hh).1, by simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  have FL := gL.1
  have φ₁L : φ₁ ∈ Gal (K ⊔ E₀) := dL' P₁ (Finset.mem_insert_self _ _) (frob_Dec f₁)
  have ebφ : AutomorphyLiftingStatement.modCyclotomicCharacter l φ₁ = AutomorphyLiftingStatement.modCyclotomicCharacter l g₀ := by
    obtain ⟨e, ρ, T⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l).1
    refine Units.ext ?_
    show eb l φ₁ = eb l g₀
    rw [← SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T φ₁F, ← SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T g₀F, mdφ e ρ T]
  have idx := rel_eq (l := l) FL fun g hg => by
    obtain ⟨k, hk⟩ := g₀z g hg
    refine ⟨φ₁ ^ k, zpow_mem φ₁L k, cyc_of ?_⟩
    rw [map_mul, map_inv, map_zpow, ebφ, hk, inv_mul_cancel]
  have cl : ∀ g ∈ Gal F, SolubleFieldChebotarev.ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal X := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g a b
    exact ⟨φ, dL P hP d, Gal_anti XV m⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, IsComplexConjugation₄ c := by
    obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    exact ⟨c, φ, hc⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨φ₀, φL, φr⟩ : ∃ φ ∈ Gal (K ⊔ E₀), φ ∈ Gal F ∧ ρb φ = ρb c₀ := by
    obtain ⟨P, hP, φ, d, m⟩ := cS c₀ cF ⟨c₀, .inr hc₀, by simp, rfl⟩
    have φF := (aS P hP).dec d
    have e : r c₀ = r φ := by
      have := hr φ φF _ (Gal_anti FV m)
      rw [mul_inv_cancel_left, kV _ m, mul_one] at this
      exact this
    exact ⟨φ, dL P hP d, φF, by rw [hρ φ φF, hρ c₀ cF, e]⟩
  have lgL : HasLargeImage₂ (Gal (K ⊔ E₀)) ρb k₀ Y := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.2.1 _ gL
    ⟨φ₀, φL, fun z => by rw [φr.2]; exact not_scalar l2 rs.fz.1 hc₀ cF (dt c₀ cF) z⟩
  have fzL : IsOpenKernelHom (Gal (K ⊔ E₀)) ρb := ⟨fun a ha b hb => rs.fz.1 a (Gal_anti FL ha) b (Gal_anti FL hb),
    let ⟨N, fN, hN⟩ := rs.fz.2; ⟨N, fN, fun g hg => hN g ⟨Gal_anti FL hg.1, hg.2⟩⟩⟩
  have irL := (kp l _ ρb k₀ Y (by omega) fL fzL lgL).1.1
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sk l F (tf F E₁ l) (K ⊔ E₀) X ρb k₀ Y (by omega) tF sT fL fX gL gX rs.fz rs.lg lgL
    (fun g hg e => cl g (Gal_anti sT.1 hg) ⟨1, .inl rfl, by simpa using hg, by
      have a : mp l (it (r g)) = mp l (it 1) := by
        have := hρ g (Gal_anti sT.1 hg)
        rw [e] at this
        rw [invTranspose_one, map_one]
        have h2 : Y⁻¹ * 1 * Y = mp l (it (r g)) := by rw [this]; group
        rw [← h2]; group
      rw [eq_of_invTranspose_eq (mp_inj a), SmoothingRotationAverages.hom_one hr]⟩)
    fun c hc => cl c (PolarisedDeformation.hf.tr_conj tF hc) ⟨c, .inr hc, by simp, rfl⟩
  have FK : F' ≤ K := lK'.trans lK
  have oK : IsEllipticCurveOver K A := EllipticTateModule.SolubleExtensionBadPlaces.isEllipticCurveOver_mono FK tK.1 oA
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty F' A oA).2.2.2.2 l).1
  have iso : Iso (Gal (K ⊔ E₀)) ρb (red (du ρ)) := iso_red (fun g hg => hρ g (Gal_anti FL hg))
    ((iA e ρ hT).mono (Gal_anti (FK.trans le_sup_left)))
  obtain ⟨π, c, ra, at'⟩ := aut mf bx cu hS gl (le_sup_left : K ≤ K ⊔ E₀) bs.2.2.1.1 bs.2.2.2 oK
    (⟨hT.1, fun g hg => hT.2 g (Gal_anti FK hg)⟩ : Tate K A e ρ) ι (AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso iso irL)
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, lgL, ⟨π, du ρ, c, ra, at', iso⟩, idx, B, b1, b2,
    bs.2.2.2 ▸ PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield b2 b3, b4, b5⟩
end TotallyRealModularity.H
end
end
section
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
theorem residualPotAutomorphyPrimeField_holds : ResidualPotAutomorphyPrimeField₂ :=
  residualPotAutomorphyPrimeField_of_baseChange BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob MoretBaillyTheory.twistedModularCurvePoint_holds modFld G.lgK G.intersectionSolubleTotallyReal_holds cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds bcX (cuspCMOf chebotarevDegreeOne_holds)
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
end TotallyRealModularity.H
end
