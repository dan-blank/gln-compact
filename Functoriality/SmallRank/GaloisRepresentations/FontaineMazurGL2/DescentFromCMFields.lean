import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CommonInductionMember
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly apM)
open AutomorphicTensorProduct (Isob CF cf satI WBC)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
open GaloisComparison (qq)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
open TotallyRealModularity.PairingOfInductions (ae_and ae_up ae_mono unit_s)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.DescentFromCMFields
open TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {R : Rep 2 (Ol l)} {ι : Ql l ≃+* ℂ}

theorem exists_embedding_extension_algClosure {K : Fld} (τ : K →+* ℂ) : ∃ φ : Qb →+* ℂ, φ.comp (algebraMap K Qb) = τ := by
  let _ := τ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[K] ℂ).toRingHom, RingHom.ext fun x => AlgHom.commutes (IsAlgClosed.lift : Qb →ₐ[K] ℂ) x⟩

theorem pw_inf_of_hw {K : Fld} [NumberField K] {w : ℤ} {h : HodgeTateWeightFamily l} (hh : IsRegularPureWeight w h) {π : Cusp K (Fin 2)}
    (e : ∀ φ : Qb →+* ℂ, π.inf (φ.comp (algebraMap K Qb)) = (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => (w : ℂ) / 2 - x)
    (τ : K →+* ℂ) : IsSymmetricWeightPairOfParity w (π.inf τ) := by
  obtain ⟨φ, rfl⟩ := exists_embedding_extension_algClosure τ
  obtain ⟨a, b, lt, sm, hj⟩ := hh (ι.symm.toRingHom.comp φ)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = b - a := ⟨(b - a).toNat, by omega⟩
  have ck : (k : ℂ) = b - a := by exact_mod_cast hk
  have cw : (w : ℂ) = a + b := by exact_mod_cast sm.symm
  refine ⟨k, by omega, ⟨-a, by omega⟩, ?_⟩
  rw [e, hj, PolarisedDeformation.apM]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  simp [Multiset.range_succ, ck, cw]
  rw [show ((a : ℂ) + b) / 2 - a = (b - a) * (1 - (2 - 1) / 2) by ring,
    show ((a : ℂ) + b) / 2 - b = -((b - a) * ((2 - 1) / 2)) by ring]

theorem inf_dn (ib : InfinitesimalCharWeakBaseChange) {k K : Fld} [NumberField k] [NumberField K] (tk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K) (h : k ≤ K)
    {ρ : Cusp k (Fin 2)} {π : Cusp K (Fin 2)} (uρ : ρ.Unitary) (uπ : π.Unitary) (b : WBC h {cf ρ two_pos} {cf π two_pos})
    (φ : Qb →+* ℂ) : ρ.inf (φ.comp (algebraMap k Qb)) = π.inf (φ.comp (algebraMap K Qb)) := by
  have e := ib k K h _ _ tk tK (unit_s uρ) (unit_s uπ) b (φ.comp (algebraMap K Qb))
  have e1 : BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf π two_pos} : Isob K) (φ.comp (algebraMap K Qb)) = π.inf (φ.comp (algebraMap K Qb)) :=
    Multiset.singleton_bind _ _
  have e2 : BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf ρ two_pos} : Isob k) (φ.comp (algebraMap k Qb)) = ρ.inf (φ.comp (algebraMap k Qb)) :=
    Multiset.singleton_bind _ _
  have e3 : (φ.comp (algebraMap K Qb)).comp (AutomorphicRepresentationsGL.incl h) = φ.comp (algebraMap k Qb) := RingHom.ext fun _ => rfl
  rw [e3, e2, e1] at e
  exact e.symm

end TotallyRealModularity.DescentFromCMFields
end
end
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
open AutomorphyLifting.E.HalfExponentBaseChange (sq tF isAttachedHalfExponent_iff baseChange_iff_isAttachedHalfExponent)
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.DescentFromCMFields
open PrimeCyclicDescent G CyclicDescentNormLemmas
variable {l : ℕ} [Fact l.Prime] {k K : Fld} [NumberField k] [NumberField K]
def tt (ι : Ql l ≃+* ℂ) (w : ℤ) (k : Fld) [NumberField k] (r : Rep 2 (Ql l)) (P : Ideal Zb) : ℂ :=
  nt ι k r P * ((√(GaloisComparison.qq k P) : ℝ) : ℂ) / sq k P w

theorem tt_inv (ι : Ql l ≃+* ℂ) (w : ℤ) {r : Rep 2 (Ql l)} (hr : IsHom (Gal k) r) {x : G} (hx : x ∈ Gal k) (P : Ideal Zb) :
    tt ι w k r (x • P) = tt ι w k r P := by
  have q : GaloisComparison.qq k (x • P) = GaloisComparison.qq k P := by
    simp only [GaloisComparison.qq]; rw [← Same.under ⟨x, hx, rfl⟩]
  simp only [tt, AutomorphyLifting.E.HalfExponentBaseChange.sq, nt_smul ι hr hx P, q]

theorem tt_top (ι : Ql l ≃+* ℂ) (w : ℤ) {r : Rep 2 (Ql l)} {P : Ideal Zb} (le : k ≤ K) (hr : IsHom (Gal k) r)
    (hP : P.IsMaximal) (u : Unram k P r) (hd : Dec P ≤ Gal K) {s : Multiset ℂ}
    (e : ∀ φ, IsFrob K P φ → (r φ⁻¹).val.charpoly.map ι.toRingHom = (s.map fun α : ℂ => X - C (sq K P w * α)).prod) :
    s.sum = tt ι w k r P := by
  have := hP
  obtain ⟨φ, f⟩ := WeilDeligneTheory.ex_frob k P
  obtain ⟨q, f'⟩ := frob_top le hP f (hd (BaseChangeAndInduction.Ch.frob_dec f))
  have t := tr_of ι _ s _ (e φ f')
  have e1 : sq K P w = sq k P w := by simp only [AutomorphyLifting.E.HalfExponentBaseChange.sq, q]
  have n1 := AutomorphyLifting.E.HalfExponentBaseChange.sq_ne k hP w
  have n2 := PrimeCyclicDescent.sq_ne k P
  rw [tt, nt_eq_trace_div_sqrt ι hr hP u f, t, e1]
  field_simp

theorem hasFr_twist_regularWeight {N : Fld} (fN : FiniteDimensional ℚ N) (ι : Ql l ≃+* ℂ) {w : ℤ} {T : Rep 2 (Ql l)} {χ : Gal k →* ℂˣ} {η : Hecke k}
    (tr : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (a : AutomorphicRepresentationsGL.IsArt χ η) (rT : AutomorphicRepresentationsGL.IsRepQ (Gal k) T) {ρ : Cusp k (Fin 2)}
    (f : AutomorphicRepresentationsGL.HasFr k ι T (tF ρ w)) : AutomorphicRepresentationsGL.HasFr k ι (AutomorphicRepresentationsGL.twF ι T χ) (tF (ρ.tw η) w) := by
  refine (AutomorphicRepresentationsGL.characterTwist_spec fN ι tr rT).2.2.2 _ _ f ?_
  have hc := AutomorphicRepresentationsGL.cont_fin (N := N) fN tr
  refine (((AutomorphicRepresentationsGL.ae_Ine_le_gal fN).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eta_unr_ae η))).and
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ))).mono fun P hP H φ hφ => ?_
  obtain ⟨⟨i, u⟩, s⟩ := H
  have u := u hP
  have s := s hP
  have := hP
  obtain ⟨hw, hi⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have e1 := PolarisedDeformation.hv.artin_local_uniformizer_eq_frobenius hc a hP u hw
  have e2 : χ φ⁻¹ = χ ⟨_, hw⟩ := by
    have : χ (φ * ⟨_, hw⟩) = 1 := tr _ (i hi.1)
    rw [map_mul] at this
    rw [map_inv]
    exact inv_eq_of_mul_eq_one_right this
  have s' : ((ρ.tw η).loc (pt k P hP).v).Sph := QuadraticExtensionCharacter.sph_tw u s
  rw [tF, tF, dif_pos hP, dif_pos hP, BaseChangeAndInduction.SupportCharacterSeparation.sat_tw AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds ρ two_pos η s s']
  rw [Multiset.map_map, Multiset.map_map, e2, e1]
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp, mul_assoc]

theorem attached_descent_prime_degree [IsTotallyReal k] [IsTotallyReal K] (gw : GaloisRepRegularParitiousWeight) (cy : CyclicPrimeDegreeUnitaryDescent) (ib : InfinitesimalCharWeakBaseChange) (ι : Ql l ≃+* ℂ) {w : ℤ} {h : HodgeTateWeightFamily l}
    (hh : IsRegularPureWeight w h) {R : Rep 2 (Ol l)} (g : GalOver k K) (hd : (k.relfinrank K).Prime) (rep : IsRep (Gal k) R)
    (un : AutomorphyLifting.UnrAe k R) (irr : Irr (Gal K) (red R)) (m : ∃ π : Cusp K (Fin 2), IsAttachedUnitaryOfWeight ι w h R π) :
    ∃ π : Cusp k (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  obtain ⟨π, uπ, iπ, aπ⟩ := m
  obtain ⟨S, hS⟩ := un
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre rep
  have rK := PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ
  obtain ⟨-, B, hB⟩ := id aπ
  have hs : AlmostAllDegreeOnePlaces K fun P hP => (sI ({cf π two_pos} : Isob K) P hP).sum = tt ι w k (gen R) P :=
    ⟨B ∪ S, fun P hP o hd => by
      have oB : Off B P := fun p m => o p (Finset.mem_union_left _ m)
      have oS : Off S P := fun p m => o p (Finset.mem_union_right _ m)
      have e : sI ({cf π two_pos} : Isob K) P hP = AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := Bx.satI_singleton₂ _ _ _
      show (sI ({cf π two_pos} : Isob K) P hP).sum = tt ι w k (gen R) P
      rw [e]
      exact tt_top ι w g.1 rQ.1 hP (unr_gen (hS P hP oS)) hd fun φ f => (hB P hP oB).2.2 φ f⟩
  obtain ⟨ρ, uρ, b⟩ := cy k K g π (tt ι w k (gen R)) hd uπ (fun x hx P => tt_inv ι w rQ.1 hx P) hs
  have dn := fun φ => (inf_dn ib (.inl ‹_›) (.inl ‹_›) g.1 uρ uπ b φ).trans (iπ φ)
  obtain ⟨R', rep', ss', fr'⟩ := gw w k ρ l ι uρ (pw_inf_of_hw hh dn)
  have rQ' := AutomorphicRepresentationsGL.isRep_genericFibre rep'
  obtain ⟨C, hC⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae ρ)
  have aρ : IsAttachedHalfExponent ρ ι w R' := ⟨rep', C ∪ {l}, fun P hP o => by
    have oC : Off C P := fun p m => o p (Finset.mem_union_left _ m)
    have hl : (l : Zb) ∉ P := o l (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Fact.out
    exact ⟨⟨hP, hC P hP oC⟩, fr' P hP hl ⟨hP, hC P hP oC⟩⟩⟩
  have aR' : IsAttachedHalfExponent π ι w R' := (baseChange_iff_isAttachedHalfExponent two_pos aρ π g.1).1 ⟨g.1, two_pos, b⟩
  obtain ⟨-, -, f'⟩ := isAttachedHalfExponent_iff.1 aR'
  obtain ⟨-, -, f⟩ := isAttachedHalfExponent_iff.1 aπ
  obtain ⟨-, -, fρ⟩ := isAttachedHalfExponent_iff.1 aρ
  have iG : Irr (Gal K) (gen R) := TensorProductLifting.irr_gen irr
  have cheb := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨Y, hY⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev cheb 2 l K ι (gen R) (gen R') (tF π w) inferInstance rK
    (PolarisedDeformation.hv.isRepQ_mono_subgroup (Gal_anti g.1) rQ') (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ iG)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff 2 l k K (gen R') inferInstance g.1 rQ'.1 ss') f f'
  obtain ⟨ψ, p1, p2⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_of_res two_pos ι g rQ.1 rQ'.1 iG Y hY
  have p3 : ∀ g : Gal k, (g : G) ∈ Gal K → ψ⁻¹ g = 1 := fun g hg => by simp [p1 g hg]
  obtain ⟨η, uη, hcη, a⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := K) ψ⁻¹ p3
  have F : AutomorphicRepresentationsGL.HasFr k ι (gen R) (tF (ρ.tw η) w) :=
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l k ι _ _ inferInstance (AutomorphicRepresentationsGL.characterTwist_spec inferInstance ι p3 rQ').1 (hasFr_twist_regularWeight inferInstance ι p3 a rQ' fρ)).1 _
      (Iso.symm ⟨Y, fun g hg => Units.ext ?_⟩)
  · have uτ : (ρ.tw η).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist uη (PairingOfInductions.unit_s uρ) (cf (ρ.tw η) two_pos)
      (Multiset.mem_map.2 ⟨_, Multiset.mem_singleton_self _, rfl⟩)
    have aτ : IsAttachedHalfExponent (ρ.tw η) ι w R := isAttachedHalfExponent_iff.2 ⟨rep, PolarisedDeformation.ka.sph_AE _, F⟩
    obtain ⟨_, _, bτ⟩ := (baseChange_iff_isAttachedHalfExponent two_pos aτ π g.1).2 aπ
    exact ⟨ρ.tw η, uτ, fun φ => (inf_dn ib (.inl ‹_›) (.inl ‹_›) g.1 uτ uπ bτ φ).trans (iπ φ), aτ⟩
  · rw [AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, p2 g hg, Units.val_mul, Units.val_mul, AutomorphicRepresentationsGL.characterTwist_val _ _ _ hg, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← map_mul]
    simp

theorem attached_descent_soluble (gw : GaloisRepRegularParitiousWeight) (cy : CyclicPrimeDegreeUnitaryDescent) (ib : InfinitesimalCharWeakBaseChange) {B : Fld} [NumberField B] (ι : Ql l ≃+* ℂ) {w : ℤ} {h : HodgeTateWeightFamily l}
    (hh : IsRegularPureWeight w h) {R : Rep 2 (Ol l)} (tB : TR B) (irr : Irr (Gal B) (red R)) (m : ∃ π : Cusp B (Fin 2), IsAttachedUnitaryOfWeight ι w h R π) (n : ℕ) :
    ∀ (F : Fld) [NumberField F], F.relfinrank B = n → TR F → SolStep F B → IsRep (Gal F) R → AutomorphyLifting.UnrAe F R →
      ∃ π : Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ e tF' ss rep un
    by_cases hFB : F = B
    · subst hFB
      exact m
    obtain ⟨k₁, nf, d, s, σ, η, hd, C, s1, lt⟩ := SolubleTowers.Tw.first_step F B ss hFB
    have := tB.2
    have := tF'.2
    have t₁ : IsTotallyReal k₁ := tr_sub s1.1
    have hr : (F.relfinrank k₁).Prime := (AutomorphicTensorProduct.relfinrank_cyc C hd).symm ▸ hd
    obtain ⟨χ₀, c, -⟩ := C.eta
    have go : GalOver F k₁ := ⟨C.le, AutomorphicRepresentationsGL.ker_norm χ₀ c (Gal_anti C.le)⟩
    obtain ⟨S, hS⟩ := un
    refine attached_descent_prime_degree gw cy ib ι hh go hr rep ⟨S, hS⟩ (Irr.mono irr (Gal_anti s1.1))
      (ih _ (e ▸ lt) k₁ rfl ⟨inferInstance, t₁⟩ s1 ⟨rep.1.mono (Gal_anti C.le), rep.2.mono (Gal_anti C.le)⟩
        ⟨S, fun P hP o g hg => hS P hP o g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti C.le (Subgroup.mem_inf.1 hg).2⟩)⟩)
end TotallyRealModularity.DescentFromCMFields
namespace TotallyRealModularity.G
theorem solWOf : SolWOf := fun gw ib AC C f T Tb _ _ _ F _ _ _ ι _ _ hh tF tB ss rep un irr m =>
  DescentFromCMFields.attached_descent_soluble gw (CyclicDescentNormLemmas.cyclicPrimeDegreeUnitaryDescent_of_traces ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh, LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal⟩ AC C f T Tb) ib ι hh tB irr m _ F rfl tF ss rep un
end TotallyRealModularity.G
end
end
