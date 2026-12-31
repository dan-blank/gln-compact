import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SphericalHeckeOperators
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
section

open scoped Matrix Classical NumberField Kronecker
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace AutomorphyLifting
namespace X
namespace AutomorphicFormAnyWeight
open AutomorphyLifting.E AutomorphyLifting.E.AutomorphicCongruenceAllRanks
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.S1
noncomputable section

def toE {l : ℕ} [Fact l.Prime] (E : Cf l) {ι : Type} (M : Matrix ι ι (Ql l)) : Matrix ι ι (OE E) :=
  if h : ∀ i j, M i j ∈ OE E then fun i j => ⟨M i j, h i j⟩ else 0

theorem map_coe_toCoefficientRing {l : ℕ} [Fact l.Prime] (E : Cf l) {ι : Type} {M : Matrix ι ι (Ql l)}
    (h : ∀ i j, M i j ∈ OE E) : (toE E M).map (↑) = M := by
  ext i j
  have e : toE E M = fun i j => ⟨M i j, h i j⟩ := dif_pos h
  rw [e]
  rfl

theorem act_tr {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) {m d : ℕ} {l : ℕ} [Fact l.Prime]
    (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l)) (w : Pl L) (h : Gv w a) (h1 : ξ (D.i w h) = 1) :
    D.act (m := m) ξ w h = D.tr w (Ql l) (Fin m × Fin d) h := by
  ext f x i
  simp [Fac.act, Fac.tr, sh, h1]

theorem autOfW' (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.X.AutOfW := by
  intro l a _ K _ ι T 𝒢 wt 𝒟 Q J E ha1 hFd hT hTmax hE hρE hξE hsmall hQ
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho =>
    ⟨fun P' h => absurd h (Finset.notMem_empty _), (hT P hP ho).1, (hT P hP ho).2⟩
  have hG0 : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => goodPlace_base_of_goodPlace hHT hw
  let D' := restrictedFactorDatum 𝒢.D (levelAtPlaces_le 𝒢.D Q J) hG0 (localInclusion_mem_levelAtPlaces 𝒢.D J hHT hQ)
  refine ⟨D', rfl, rfl, fun η hη => ?_⟩
  have hcmp : ∀ x, 𝒟.gd x → AutomorphyLifting.E.LocalGlobalCompatibleEveryRank (𝒟.π x) ι (𝒟.r x) := fun x hx =>
    (hGal l a K ι (𝒟.π x) (by omega) hFd (𝒟.mem x hx).conjSelfDual₂ ⟨wt, (𝒟.mem x hx).wt⟩).2 (𝒟.r x) (𝒟.att x hx) (𝒟.ss x)
  have hnl : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → (l : 𝓞 K) ∉ w.asIdeal := fun w hw h => by
    obtain ⟨P, o⟩ := _root_.TameTaylorWilesSystems.A2.exists_prime_over_place₂ w
    exact natCast_not_mem_of_goodPlace hHT hw o ((ReducedTraces.natCast_mem_iff_of_over o l).2 h)
  have hξ1 : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ h, 𝒟.ξ (𝒢.D.i w h) = 1 :=
    fun w hw h => 𝒟.ξ1 w (hG0 w hw) (hnl w hw) h
  have hact : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ h, 𝒢.D.act 𝒟.ξ w h = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h :=
    fun w hw h => act_tr 𝒢.D 𝒟.ξ w h (hξ1 w hw h)
  have hloc : ∀ x (w : Pl K), 𝒟.gd x → Gd (PolarisedDeformation.kp K) T w → 𝒟.V x ≤ Submodule.span (Ql l)
      {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l),
        (∀ y, φ y ∈ 𝒟.V x) ∧ (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) _ h (φ y)) ∧
        ∃ y, f = φ y} := fun x w hx hw => by
    have := 𝒟.loc x w hx (hG0 w hw)
    simpa only [hact w hw] using this
  have hmap : ∀ A B : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E),
      (A * B).map ((↑) : OE E → Ql l) = A.map (↑) * B.map (↑) := fun A B =>
    Matrix.map_mul (f := (OE E).subtype)
  have c1 : cQ 𝒢 E Q η 1 = 1 := Finset.prod_eq_one fun w hw => by
    simpa using (hη.1 w hw).2.2.1
  have cmul : ∀ g ∈ 𝒢.D.levelAtPlaces Q J, ∀ h ∈ 𝒢.D.levelAtPlaces Q J,
      cQ 𝒢 E Q η (g * h) = cQ 𝒢 E Q η g * cQ 𝒢 E Q η h := fun g hg h hh => by
    simp only [cQ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hgw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hg).2 w hw
    have hhw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hh).2 w hw
    have hm := (hη.1 w hw).2.2.2.1 (𝒢.D.p w h⁻¹) (by rw [map_inv]; exact inv_mem hhw) (𝒢.D.p w g⁻¹)
      (by rw [map_inv]; exact inv_mem hgw)
    rw [mul_inv_rev, map_mul]
    exact hm.trans (mul_comm _ _)
  have cinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, cQ 𝒢 E Q η (g * 𝒢.D.i w h) = cQ 𝒢 E Q η g :=
    fun w hw g h => by
      simp only [cQ]
      refine Finset.prod_congr rfl fun w' hw' => ?_
      rw [mul_inv_rev, map_mul, map_inv, 𝒢.D.po w w' (hG0 w hw) (hQ w' hw') (apart_Q hHT hw hw') h, inv_one,
        one_mul]
  have tinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = 𝒢.τ 𝒟.ξ g :=
    fun w hw g h => by simp only [DefiniteUnitaryGroupDatum.τ, 𝒢.inv w (hG0 w hw) g h, map_mul, hξ1 w hw h, mul_one]
  let tW : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E) :=
    fun g => toE E (cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g)
  have tW_map : ∀ g ∈ 𝒢.U, (tW g).map (↑) = cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g := fun g hg =>
    map_coe_toCoefficientRing E fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply]
      exact mul_mem (cQ_mem_OE 𝒢 E Q η g) (mul_mem (hρE g _ _) (hξE g hg _ _))
  have hlevU : ∀ g ∈ 𝒢.D.levelAtPlaces Q J, g ∈ 𝒢.U := fun g hg => levelAtPlaces_le 𝒢.D Q J hg
  have inj : ∀ {A B : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)},
      A.map (↑) = B.map ((↑) : OE E → Ql l) → A = B := fun h =>
    Matrix.map_injective Subtype.val_injective h
  let 𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E tW :=
    { X := 𝒟.X
      V := 𝒟.V
      r := 𝒟.r
      rep := ⟨inj (by
          rw [tW_map 1 (one_mem _), tau_one, c1, one_smul]; ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl),
        fun g hg h hh => inj (by
          rw [hmap, tW_map _ (mul_mem (hlevU g hg) (hlevU h hh)), tW_map g (hlevU g hg), tW_map h (hlevU h hh),
            cmul g hg h hh, tau_mul 𝒢 𝒟.ξ (hlevU g hg) (hlevU h hh), smul_mul_smul_comm])⟩
      inv := fun w hw g h => by
        show toE E (cQ 𝒢 E Q η (g * 𝒢.D.i w h) • 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h)) = toE E _
        rw [cinv w hw, tinv w hw]
      small := hsmall
      stab := fun x w hw h f hf => by
        have := 𝒟.stab x w (hG0 w hw) h f hf
        rwa [hact w hw] at this
      span := fun Q' b χ hAd => by
        have hS : D'.S 𝒢.Δ (fun g => (tW g).map (↑)) Q' b χ =
            D'.S 𝒢.Δ (fun g => cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g) Q' b χ :=
          _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Fm_eq_of_eq_on_subgroup fun u hu => by
            have : u ∈ 𝒢.U := hlevU u hu.1
            simp only [tW_map u this]
        rw [hS, S_eq hHT 𝒢.D D' rfl J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ)
          (fun g => cQ 𝒢 E Q η g • 𝒢.τ 𝒟.ξ g) (fun g => rfl) hAd]
        exact 𝒟.span _ _ _ (isAdmissibleOpenLevel_combinedLevel hF hHT hη hAd)
      cont := 𝒟.cont
      pol := 𝒟.pol
      inert := fun x P hP _ hnot => 𝒟.inert x P hP hnot
      sph := fun x w P hw hOv hne => 𝒟.sph x w P (hG0 w hw) hOv (natCast_not_mem_of_goodPlace hHT hw hOv) hne
      ps := fun x w P ϖ b hb χ u hirr hw hOv hϖ hmono hχ hdist hpar f hf hf0 hu => by
        have hx : 𝒟.gd x := 𝒟.up x (TensorProductLifting.irr_gen hirr)
        exact ps_field0 hF hU hJ hPs hL hG ι K (by omega) (𝒟.π x) (𝒟.r x) (𝒟.cont x) (hcmp x hx)
          w P hOv (natCast_not_mem_of_goodPlace hHT hw hOv) (hw P hOv).2 _ (𝒟.V x) (hloc x w hx hw) ϖ b hb χ u
          hϖ hmono hχ hdist hpar f hf hf0 hu }
  refine ⟨tW, 𝒜, Equiv.refl _, fun g hg i j => ?_, fun x => ⟨rfl, rfl⟩⟩
  have := congrFun (congrFun (tW_map g hg) i) j
  simpa [cQ] using this

end
end AutomorphicFormAnyWeight
end X
end AutomorphyLifting
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.AdmissibleWeightFixedVector
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem rev_cast (i : Fin n) : ((i.rev.val : ℕ) : ℝ) = (n : ℝ) - 1 - i.val := by
  have h : i.rev.val + i.val + 1 = n := by
    have := Fin.val_rev i
    have := i.2
    omega
  have h' : ((i.rev.val : ℕ) : ℝ) + i.val + 1 = n := by exact_mod_cast h
  linarith

theorem wtOk_of_conjSelfDual {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {a : (K →+* ℂ) → Fin n → ℤ} (hc : PolarisedDeformation.IsUnitaryConjSelfDual π) (ha : π.Wt a) : IsDominantConjSelfDualWeight a := by
  obtain ⟨-, hCM, e⟩ := hc
  intro φ
  refine ⟨(ha φ).1, fun i => ?_⟩
  set φ' := NumberField.ComplexEmbedding.conjugate φ with hφ'
  have h1 : π.inf φ' = (π.inf φ).map (-·) := by
    rw [hφ', ← UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_complexConj, e, CyclicBaseChange.A.UnitaryCuspFormDual.inf_dual]
  rw [(ha φ).2, (ha φ').2, Multiset.map_map] at h1
  let f : Fin n → ℝ := fun i => -(a φ' i : ℝ) - ((n : ℝ) - 1) / 2 + i.val
  let g : Fin n → ℝ := fun i => (a φ i.rev : ℝ) + ((n : ℝ) - 1) / 2 - i.rev.val
  have hf : StrictMono f := fun x y h => by
    have h2 : (a φ' y : ℝ) ≤ a φ' x := by exact_mod_cast (ha φ').1 h.le
    have h3 : (x.val : ℝ) < y.val := by exact_mod_cast h
    simp only [f]; linarith
  have hg : StrictMono g := fun x y h => by
    have h2 : (a φ x.rev : ℝ) ≤ a φ y.rev := by exact_mod_cast (ha φ).1 (Fin.rev_le_rev.2 h.le)
    have h3 : (x.val : ℝ) < y.val := by exact_mod_cast h
    simp only [g, rev_cast]; linarith
  have hr : Set.range f = Set.range g := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      have h2 : ((f i : ℝ) : ℂ) ∈ Finset.univ.val.map fun i => -((a φ' i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) :=
        Multiset.mem_map.2 ⟨i, by simp, by simp [f, AutomorphicRepresentationsGL.rhoB]; ring⟩
      rw [h1] at h2
      obtain ⟨j, -, e'⟩ := Multiset.mem_map.1 h2
      refine ⟨j.rev, Complex.ofReal_injective ?_⟩
      rw [← e']
      simp [g, AutomorphicRepresentationsGL.rhoB]; ring
    · rintro ⟨i, rfl⟩
      have h2 : ((g i : ℝ) : ℂ) ∈ Finset.univ.val.map
          ((fun x => -x) ∘ fun i => -((a φ i : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) :=
        Multiset.mem_map.2 ⟨i.rev, by simp, by simp [g, AutomorphicRepresentationsGL.rhoB]; ring⟩
      rw [← h1] at h2
      obtain ⟨j, -, e'⟩ := Multiset.mem_map.1 h2
      refine ⟨j, Complex.ofReal_injective ?_⟩
      rw [← e']
      simp [f, AutomorphicRepresentationsGL.rhoB]; ring
  have h2 := congrFun ((hf.range_inj hg).1 hr) i
  simp only [f, g, rev_cast] at h2
  have h3 : (a φ' i : ℝ) = ((-a φ i.rev : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast h3

variable {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {wt wt' : (K →+* ℂ) → Fin n → ℤ}

end
end AutomorphyLifting.AdmissibleWeightFixedVector
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.AdmissibleWeightFixedVector
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem pow_dvd_residueCard_sub_one {K : Fld} {P : Ideal Zb} {N : ℕ} (hN : 0 < N) (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (h : loc K P ≤ Gal (cyc (l ^ N))) : l ^ N ∣ TameTaylorWilesSystems.residueFieldCard₃ K P - 1 ∧ 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ K P := by
  have : NumberField K := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have lp : l.Prime := Fact.out
  have hM : 1 < l ^ N := Nat.one_lt_pow hN.ne' lp.one_lt
  have : NeZero ((l ^ N : ℕ) : Qb) := ⟨by exact_mod_cast (by omega : l ^ N ≠ 0)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (l ^ N) Qb)
    (Polynomial.degree_cyclotomic_pos (l ^ N) Qb (by omega)).ne.symm
  have hz' : IsPrimitiveRoot z (l ^ N) := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ K P :=
    LocalLiftingRing.B.pow_fix hP hp hpP (Nat.Coprime.pow_left N (LocalLiftingRing.B.cop_l hl hp hpP)) hz'.pow_eq_one hφ.2
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (h (LocalLiftingRing.B.frob_loc hK hP hφ)) z (IntermediateField.subset_adjoin _ _ hz'.pow_eq_one)
  have hz0 : z ≠ 0 := hz'.ne_zero (by omega)
  have hz1 : z ≠ 1 := fun e => by
    have := hz'.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have := Nat.dvd_one.1 (this.1 e)
    omega
  have hq : 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ K P := by
    by_contra h0
    rw [Nat.lt_one_iff.1 (not_le.1 h0), pow_zero] at h1
    exact hz1 (h2.symm.trans h1)
  have h3 : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) = 1 := by
    have e : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hq, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e
  exact ⟨hz'.dvd_of_pow_eq_one _ h3, hq⟩

theorem splitPlaces_empty : IsStableSplitPrimeSet K ∅ := ⟨by simp, by simp, ⟨∅, by simp⟩, by simp⟩

def UnionPrimesOverEll (l : ℕ) (U : Set (Ideal Zb)) : Set (Ideal Zb) := {P | P ∈ U ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)}

theorem Ws_Wl_of_split {U : Set (Ideal Zb)} (hU : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K U)
    (hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P) : IsStableSplitPrimeSet K (UnionPrimesOverEll l U) := by
  obtain ⟨B, hB⟩ := hU.fin
  refine ⟨fun P h => h.elim (hU.max P) (·.1), fun P h => h.elim (hU.spl P) fun h => hspl P h.1 h.2,
    ⟨insert l B, fun P h hO => ?_⟩, fun P h g hg => ?_⟩
  · rcases h with h | h
    · exact hB P h fun p hp hp' => hO p (Finset.mem_insert_of_mem hp) hp' 
    · exact hO l (by simp) Fact.out h.2
  · rcases h with h | h
    · exact .inl (hU.inv P h g hg)
    · exact .inr ⟨WeilDeligneTheory.max_smul g h.1, (UnitaryFormTowers.same_nat ⟨g, hg, rfl⟩ l).1 h.2⟩

def IwahoriOrPrincipalCongruence (l n m : ℕ) (w : Pl K) : Subgroup (Gv w n) :=
  if (l : 𝓞 K) ∈ w.asIdeal then SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m else IwahoriSubgroup₃ w n

variable {m : ℕ} {w : Pl K}

theorem JJ_eq_principalCongruenceSubgroup_of_mem (h : (l : 𝓞 K) ∈ w.asIdeal) : IwahoriOrPrincipalCongruence l n m w = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m := if_pos h
theorem JJ_eq_iwahori_of_not_mem (h : (l : 𝓞 K) ∉ w.asIdeal) : IwahoriOrPrincipalCongruence l n m w = IwahoriSubgroup₃ w n := if_neg h

variable {ι : Ql l ≃+* ℂ} {ψ : ∀ w : Pl K, AddChar (Fv w) ℂ} {β : ∀ w : Pl K, Fin n → Fv w}
  {χ : ∀ w : Pl K, Fin n → Fv w → Ql l}

theorem isOpen_iwahoriOrPrincipalCongruence (w : Pl K) : IsOpen (IwahoriOrPrincipalCongruence l n m w : Set (Gv w n)) := by
  by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open m
  · rw [JJ_eq_iwahori_of_not_mem h]; exact par_open _

theorem isCompact_JJ (w : Pl K) : IsCompact (IwahoriOrPrincipalCongruence l n m w : Set (Gv w n)) := by
  by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_compact m
  · rw [JJ_eq_iwahori_of_not_mem h]; exact par_compact _

theorem admissible_iwahoriOrPrincipalCongruence_one {Q : Finset (Pl K)} (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun _ _ => (1 : Ql l)) := by
  refine adm_one hgd hap (fun w _ => ?_) (fun w _ => ?_)
  all_goals by_cases h : (l : 𝓞 K) ∈ w.asIdeal
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx m
  · rw [JJ_eq_iwahori_of_not_mem h]; exact UnitaryFormTowers.parahoric_le_integral _
  · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]; exact ⟨m, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL m⟩
  · rw [JJ_eq_iwahori_of_not_mem h]; exact ⟨1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩

theorem fix_vec (hG : BaseChangeAndInduction.Glob) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (w : Pl K) (hn : 0 < n) :
    ∃ (m : ℕ) (y : (π.loc w).Y), y ≠ 0 ∧ ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m, (π.loc w).π g y = y := by
  obtain ⟨⟨hs, hnt, -⟩, -⟩ := hG K n π w hn
  obtain ⟨y, hy⟩ := exists_ne (0 : (π.loc w).Y)
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := w) (ι := Fin n) ((hs y).mem_nhds (by simp))
  exact ⟨m, y, hy, hm⟩
end
end AutomorphyLifting.AdmissibleWeightFixedVector
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.E.SphericalVectorStep
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {wt wt' : (K →+* ℂ) → Fin n → ℤ}

theorem inf_levelForms_ne_bot_of_fixed_of_spherical (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) {x : 𝒟.X} (hg : 𝒟.gd x) (hx : 𝒟.π x = π)
    {W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K ∅ W ∅ Q) (J : ∀ w : Pl K, Subgroup (Gv w n))
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)))
    (hiso : ∀ w ∈ Q, ∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ g ∈ J w, (π.loc w).π g y = y)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → P ∉ W → PolarisedDeformation.Sph π P) :
    𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => 1) ≠ ⊥ := by
  refine 𝒟.glob x Q J _ hg hA (fun w hw => ?_) (fun w hg ha => ?_)
  · rw [hx]
    obtain ⟨y, h0, hy⟩ := hiso w hw
    exact iso_ne h0 fun g hg => by simpa using hy g hg
  · rw [hx]
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨-, h2⟩ := hq.back w P o hg ha
    obtain ⟨hP, hv⟩ := hs P o.1 h2
    rwa [S1.place_eq_of_over o hP] at hv

theorem spherical_of_inf_levelForms_ne_bot (hO : AutomorphyLifting.E.T.Out0) (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) {x : 𝒟.X} (hg : 𝒟.gd x)
    {W : Set (Ideal Zb)} {Q : Finset (Pl K)} (hq : PlaceRepresentativeProperties K ∅ W ∅ Q) {J : ∀ w : Pl K, Subgroup (Gv w n)}
    {η : ∀ w : Pl K, Gv w n → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hne : 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) {P : Ideal Zb} (hP : P.IsMaximal)
    (hW : P ∉ W) : PolarisedDeformation.Sph (𝒟.π x) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨g, ha⟩ := hq.out _ P (UnitaryFormTowers.liesOver_place₂ hP) (by simp) hW hs
    exact (hO l n K ι 𝒢 wt 𝒟 Q J η x _ hg hA hne).1 P g ha (UnitaryFormTowers.liesOver_place₂ hP)
  · exact (𝒟.mem x hg).inert P hP hs

theorem exists_good_constituent_iso_reduction (hB : AutomorphyLifting.E.T.CongB0) (hAt : AutomorphyLifting.E.At) (𝒢 : DefiniteUnitaryGroupDatum l n K ∅) (𝒟 : UD0 𝒢 ι wt) (𝒟' : UD0 𝒢 ι wt')
    (hn : 0 < n) (hfd : PolarisedDeformation.Fd K) (h1 : 𝒢.n = 1) (hρ : ∀ g, 𝒢.ρ g = 1) {r : Rep n (Ol l)}
    (hu : π.Unitary) (hπ : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r) (hirr : Irr (Gal K) (red r)) {x₀ : 𝒟.X} (hg : 𝒟.gd x₀)
    (hx : 𝒟.π x₀ = π) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w n))
    (η η' : ∀ w : Pl K, Gv w n → Ql l) (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) (hA' : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η')
    (hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J))
    (hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1)
    (hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1)
    (hv : 𝒟.V x₀ ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥) :
    ∃ x', 𝒟'.gd x' ∧ 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J η' ≠ ⊥ ∧ AutomorphyLiftingStatement.Iso (Gal K) (red (𝒟'.r x')) (red r) := by
  obtain ⟨x', hv', hcg⟩ := hB l n K ι 𝒢 wt wt' 𝒟 𝒟' Q J η η' hfd h1 hρ hA hA' hsm hcl hdeep x₀ hv
  have hatt := 𝒟.att x₀ hg
  rw [hx] at hatt
  obtain ⟨X, hX⟩ := (((hAt l n K ι π (AutomorphyLifting.E.hf n) r).2 hn hu hπ).2.2.2.1 _ hatt).2.2 hirr
  have htr : ∀ g ∈ Gal K, (red (𝒟'.r x') g).val.trace = (red r g).val.trace := fun g hg' => by
    rw [hcg g hg', show red (𝒟.r x₀) g = red (cj X r) g by simp only [red, hX g hg'], red_conjRep₂]
    have e : ∀ A B : GL (Fin n) (kl l), (A * B * A⁻¹).val.trace = B.val.trace := fun A B => by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    exact e _ _
  have hhom : IsHom (Gal K) (red r) := fun a ha b hb => by
    simp only [red, hπ.1.1 a ha b hb, map_mul]
  obtain ⟨Y, -, hY⟩ := _root_.TameTaylorWilesSystems.TaylorWilesLevels.lift l n (Gal K) (red r) (𝒟'.r x') hn hhom hirr (𝒟'.cont x') htr
  have hiso : AutomorphyLiftingStatement.Iso (Gal K) (red (𝒟'.r x')) (red r) :=
    ⟨Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) Y, fun g hg' => by
      rw [← hY g hg', red_conjRep₂]; rfl⟩
  exact ⟨x', 𝒟'.up x' (TensorProductLifting.irr_gen (hirr.iso hiso.symm)), hv', hiso⟩
end
end AutomorphyLifting.E.SphericalVectorStep
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.E
noncomputable section
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep

theorem cong10_of (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hB : AutomorphyLifting.E.T.CongB0) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hAt : AutomorphyLifting.E.At) (hP : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (_hP' : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (_hT : _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree)
    (_hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.E.CongruenceWeightZero := by
  intro n
  refine ⟨n + 1, ?_⟩
  intro l _ K _ ι π r U hr hwt hBf hL hatt hirr hUd hUi hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨𝒢, h1, hρ, hE⟩ := hU l n K ι hr.one hBf
  obtain ⟨𝒟⟩ := hE 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, hwt, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hUd) (by simp) (by simp) (by simp)
  have hdiv : ∀ w ∈ Q, l ∣ Ideal.absNorm w.asIdeal - 1 := fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    have hPU := hq.mem w hw P o
    have h1 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2
    have h2 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
    rw [h2] at h1
    exact (Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))).1 h1.symm
  have hchi : ∀ w : Pl K, ∃ χ : Fin n → Fv w → Ql l, w ∈ Q → (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := fun w => by
    by_cases hw : w ∈ Q
    · obtain ⟨χ, h⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w n 1 (by have := hL.1; rw [pow_one]; omega)
        (by rw [pow_one]; exact hdiv w hw)
      exact ⟨χ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose χ hχ using hchi
  let J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => IwahoriSubgroup₃ w n
  let η' : ∀ w : Pl K, Gv w n → Ql l := fun w => chB w (fun i : Fin n => i.val) (χ w)
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) := adm_one hq.gd hq.apart
    (fun _ _ => UnitaryFormTowers.parahoric_le_integral _) (fun _ _ => ⟨1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩)
  have hA2 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η' := admissible_iwahori_tameChar hq.gd hq.apart χ fun w hw => (hχ w hw).1
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
    small_lev 𝒢 (by have := hL.1; omega) hL.2 Q J hq.gd fun _ _ => par_open _
  have hv0 := inf_levelForms_ne_bot_of_fixed_of_spherical 𝒢 𝒟 hg₀ hx₀ hq J hA1 (fun w hw => by
    obtain ⟨P, o⟩ := exists_prime_over_place₂ w
    obtain ⟨⟨hP, y, h0, hy⟩, -⟩ := hUi P (hq.mem w hw P o)
    have e := S1.place_eq_of_over o hP
    subst e
    exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩) hout
  have hcl : ∀ w ∈ Q, ∀ g ∈ J w, ‖(1 : Ql l) - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1 := fun w hw g hg => by
    refine ⟨by simp, ?_⟩
    exact ReductionIsomorphism.norm_blockChar_sub_one_lt_one (hχ w hw).1 (hχ w hw).2.1 hg
  have hξ : ∀ u : 𝒢.Γ, ∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1 := fun u i j => by
    simp [(𝒟.zero rfl).2]
  obtain ⟨x', hg', hv', hiso⟩ := exists_good_constituent_iso_reduction hB hAt 𝒢 𝒟 𝒟 hn0 hfd h1 hρ hr.conjSelfDual₂.1 hatt hirr hg₀ hx₀ Q J _ _
    hA1 hA2 hsm hcl (fun u _ => ⟨hξ u, hξ u⟩) hv0
  have hm := 𝒟.mem x' hg'
  refine ⟨𝒟.π x', 𝒟.r x', ⟨hm.conjSelfDual₂, hm.wt⟩, 𝒟.att x' hg', hiso, ?_,
    fun P hPm h => spherical_of_inf_levelForms_ne_bot hO 𝒢 𝒟 hg' hq hA2 hv' hPm h⟩
  refine forall_exists_principalSeries_of_over hLo hfd hn0 hm.conjSelfDual₂ hq fun w hw P o => ?_
  obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟 Q J η' x' w hg' hA2 hv').2 hw (par_compact _)
  refine hP n K (𝒟.π x') w P (fun i y => ι (χ w i y)) hn0 hm.conjSelfDual₂.1 o
    (fun i => S1.tame_map ι ((hχ w hw).1 i)) (fun i j hij => ?_) (iso_ne h0 fun g hg => ?_)
  · obtain ⟨y, h1, h2⟩ := (hχ w hw).2.2 i j hij
    exact ⟨y, h1, fun e => h2 (ι.injective e)⟩
  · rw [hz g hg, S1.map_blockCharacter₂]
end
end AutomorphyLifting.E
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut

theorem autOfW (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGl : BaseChangeAndInduction.Glob) : AutOfW :=
  AutomorphicFormAnyWeight.autOfW' hG hF hU hJ hPs hL hGl

end AutomorphyLifting.X

end
