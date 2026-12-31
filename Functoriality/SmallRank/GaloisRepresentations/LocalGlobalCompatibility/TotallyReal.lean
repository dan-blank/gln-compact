import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Functoriality.SmallRank.EllipticCurves.HasseWeil.IntegralJInvariant
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.TateModule
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
import Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.SelfDualUnitary
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.UnramifiedPlaces
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace LocalGlobalTotallyRealAssembly
variable {l : ℕ} [Fact l.Prime]

theorem trivialMonodromy_shift_iff {x : Pt} (c : ℝ) (φ : Par x) : NoN (SymmetricPowerDeduction.Loc.shift c φ) ↔ NoN φ := by
  unfold NoN SymmetricPowerDeduction.Loc.shift
  simp only [Multiset.forall_mem_map_iff]

theorem trivialMonodromy_of_unramified {x : Pt} {φ : Par x} (h : SymmetricPowerDeduction.Loc.Unr φ) : NoN φ := fun e he => (h e he).1

theorem normalizedParameter_eq_shift {m : ℕ} (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal) :
    π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π) :=
  (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m (π.pt P hP) π.π).2.2.2.1

end LocalGlobalTotallyRealAssembly
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter

theorem tr_map {m : ℕ} {E E' : Type} [Field E] [Field E'] (f : E →+* E') (A : Matrix (Fin m) (Fin m) E) :
    (A.map f).trace = f A.trace := by
  simp [Matrix.trace, map_sum]

theorem sum_tr {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} {p : Polynomial ℂ} (hp : Polynomial.aeval M p = 0)
    (X : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (M ^ (n + i) * X).trace = 0 := by
  have h := congrArg (fun Q => (Q * (M ^ n * X)).trace) hp
  simp only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.zero_mul, Matrix.trace_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, ← pow_add, add_comm n i]

theorem rec_zero {p : Polynomial ℂ} (h0 : p.coeff 0 ≠ 0) {u : ℕ → ℂ}
    (hu : ∀ n, ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n + i) = 0) (n0 : ℕ)
    (hz : ∀ n, n0 ≤ n → u n = 0) (n : ℕ) : u n = 0 := by
  have key : ∀ j n, n0 ≤ n + j → u n = 0 := by
    intro j
    induction j with
    | zero => intro n hn; exact hz n (by simpa using hn)
    | succ j ih =>
      intro n hn
      have e := hu n
      rw [Finset.sum_range_succ'] at e
      have z : ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) * u (n + (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [ih (n + (i + 1)) (by omega), mul_zero]
      rw [z, zero_add, add_zero] at e
      exact (mul_eq_zero.1 e).resolve_left h0
  exact key n0 n (by omega)

theorem cpoly_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (h : M.det ≠ 0) : M.charpoly.coeff 0 ≠ 0 := by
  intro z
  apply h
  rw [Matrix.det_eq_sign_charpoly_coeff, z, mul_zero]

theorem seq_eq {m : ℕ} {M M' X Y : Matrix (Fin m) (Fin m) ℂ} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) (n0 : ℕ)
    (h : ∀ n, n0 ≤ n → (M ^ n * X).trace = (M' ^ n * Y).trace) : X.trace = Y.trace := by
  set p := M.charpoly * M'.charpoly
  have a : Polynomial.aeval M p = 0 := by simp [p, Matrix.aeval_self_charpoly]
  have b : Polynomial.aeval M' p = 0 := by simp [p, Matrix.aeval_self_charpoly]
  have c : p.coeff 0 ≠ 0 := by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero (cpoly_zero hM) (cpoly_zero hM')
  have e := rec_zero c (u := fun n => (M ^ n * X).trace - (M' ^ n * Y).trace) (fun n => by
      simp only [mul_sub, Finset.sum_sub_distrib, sum_tr a X n, sum_tr b Y n, sub_zero])
    n0 (fun n hn => sub_eq_zero.2 (h n hn)) 0
  have e' : (M ^ 0 * X).trace - (M' ^ 0 * Y).trace = 0 := e
  simpa using sub_eq_zero.1 e'

theorem tr_all {x : Pt} {m : ℕ} (A B : x.W →* Mat m ℂ)
    (h : ∀ w : x.W, deg x.k x.P w < 0 → (A w).trace = (B w).trace) (w : x.W) : (A w).trace = (B w).trace := by
  have := x.fd; have := x.max
  let F : x.W := ⟨Phi x.k x.P, (TotallyRealModularity.TateModuleCompatibility.weil'.phi x).1⟩
  have dF : deg x.k x.P F = -1 := (TotallyRealModularity.TateModuleCompatibility.weil'.phi x).2.1
  have dpow : ∀ n : ℕ, deg x.k x.P ((F ^ n * w : x.W) : G) = -n + deg x.k x.P w := fun n => by
    rw [Subgroup.coe_mul, Subgroup.coe_pow, TotallyRealModularity.TateModuleCompatibility.weil'.mul x _ (pow_mem F.2 n) _ w.2, ← zpow_natCast,
      deg_zpow F.2, dF]; ring
  have d0 : ∀ C : x.W →* Mat m ℂ, (C F).det ≠ 0 := fun C z => by
    have inv : C F * C F⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have := congrArg Matrix.det inv
    rw [Matrix.det_mul, z, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine seq_eq (d0 A) (d0 B) ((deg x.k x.P w).toNat + 1) fun n hn => ?_
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact h _ (by rw [dpow]; omega)

theorem character_eq_of_trace_eq₂ {x : Pt} {m : ℕ} {A B : x.W →* Mat m ℂ} (h : ∀ w, (A w).trace = (B w).trace) : ch A = ch B := by
  funext g
  by_cases hg : g ∈ x.W
  · simp only [ch, subgroupExtendByZero_of_mem₂ _ hg, h]
  · simp only [ch, subgroupExtendByZero_of_not_mem _ hg]

theorem N0_of_unr {x : Pt} {m : ℕ} {r : G → Mat m ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ m} (a : AlgebraicWeilDeligne r V) {K : Fld}
    (fK : FiniteDimensional ℚ K) (h : ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal K → r σ = 1) : V.N = 0 := by
  obtain ⟨t, N₀, fN, e, ex⟩ := a.t
  have := fN; have := fK
  obtain ⟨σ, hσ, hσK, t0⟩ := ex (N₀ ⊔ K) inferInstance
  have e1 := (e σ hσ (Gal_anti le_sup_left hσK)).symm.trans (h σ hσ (Gal_anti le_sup_right hσK))
  have z := WeilDeligneTheory.exp_inj (V.nil.smul _) .zero (e1.trans IsNilpotent.exp_zero.symm)
  exact (smul_eq_zero_iff_right t0).1 z

end AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
open AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter

theorem localParameterFromTraces_holds : LocalParameterFromTraces := by
  intro l m _ x ι r φ hrep hl hd hn htr hunr
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  have aw := ((AutomorphicRepresentationsGL.Wf.wd_spec hl hr).awd).map ι.toRingHom
  obtain ⟨V', hV'⟩ := LocalCoefficients.Det.ex_wd (n := m) φ hd
  obtain ⟨K, fK, hK⟩ := hunr
  have N0 : ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).N = 0 :=
    N0_of_unr aw fK fun σ hσ hσK => by simp [hK σ hσ hσK]
  have N0' : V'.N = 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.N_iff V').2 (by rw [hV']; exact hn)
  show ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).par = φ
  rw [← hV', WeilDeligneTheory.P.par_N0 _ N0, WeilDeligneTheory.P.par_N0 V' N0']
  congr 1
  refine character_eq_of_trace_eq₂ (tr_all _ _ fun w hw => ?_)
  have e1 : ((gen r w).val).map ι.toRingHom = _ := AutomorphicRepresentationsGL.Wf.eq_N0 aw N0 w
  have e2 : ι.toRingHom ((gen r w).val.trace) = ι ((gen r w).val.trace) := rfl
  rw [← e1, tr_map, e2, htr w w.2 hw]
  have := congrFun (WeilDeligneTheory.P.character_par V') (w : G)
  rw [hV', ch, subgroupExtendByZero_coe] at this
  exact this

theorem weilDeligneTraceCharacter_holds : WeilDeligneTraceCharacter := by
  intro l m _ x ι r hrep hl hn g hg
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  have aw := ((AutomorphicRepresentationsGL.Wf.wd_spec hl hr).awd).map ι.toRingHom
  have N0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.N_iff _).2 hn
  have e1 : ((gen r g).val).map ι.toRingHom = _ := AutomorphicRepresentationsGL.Wf.eq_N0 aw N0 ⟨g, hg⟩
  show _ = chP x ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).par g
  rw [WeilDeligneTheory.P.character_par, ch, subgroupExtendByZero_of_mem₂ _ hg, ← e1, tr_map]
  rfl

end AutomorphyLifting.TrivialMonodromyCompatibility

end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility.IrreducibleTrivialRestriction
theorem irrTriv {x : Pt} (c : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → c.1 g = c.1 1 := by
  obtain ⟨n, ρ, ⟨N, fd, hN⟩, -, -, e⟩ := c.2
  refine ⟨N, fd, fun g hg hn => ?_⟩
  have m : g ∈ x.W := (weil.le x).1 hg
  have t : ρ ⟨g, m⟩ = 1 := hN ⟨g, m⟩ hg hn
  rw [e, ch, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ (one_mem _), t]
  exact congrArg Matrix.trace (map_one ρ).symm
end AutomorphyLifting.TrivialMonodromyCompatibility.IrreducibleTrivialRestriction
namespace AutomorphyLifting.TrivialMonodromyCompatibility
theorem trivialMonodromyPotentiallyUnramified_holds : TrivialMonodromyPotentiallyUnramified := by
  intro x φ hN
  choose Nf fdf hf using fun c : BoundedIrreducibleWeilCharacter x.k x.P => IrreducibleTrivialRestriction.irrTriv c
  obtain ⟨M, fM, -, hM⟩ := exists_big (fun e : φ.toFinset => Nf e.1.1.1) fun e => fdf _
  have := x.fd
  have : FiniteDimensional ℚ ↥(x.k ⊔ M) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨N, h1, h2, h3⟩ := exists_normal (x.k ⊔ M)
  refine ⟨N, h1, ⟨le_sup_left.trans h2, fun g _ h hh => h3 g h hh⟩, fun y hP hk hI => ?_⟩
  have o : Ov x y 1 := ⟨hk, one_mem _, by rw [one_smul, hP]⟩
  intro e he
  obtain ⟨b, hb, c, hc, rfl⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.res_mem he
  refine ⟨hN b hb, ?_⟩
  obtain ⟨n, -, B⟩ := b.1.1.isB (b := True)
  refine ClassFieldsTheory.G.unr_all (o.res weil B) (fun g hg => ?_) c hc
  have i1 : g ∈ Ine x.P := hP ▸ hg.1
  have m1 : g ∈ LocalInertiaGroup x.k x.P := ⟨i1, Gal_anti hk hg.2⟩
  have m2 : g ∈ Gal (Nf b.1.1) := hM ⟨b, Multiset.mem_toFinset.2 hb⟩
    (Gal_anti (le_sup_right.trans h2) (hI ⟨i1, hg.2⟩))
  rw [restrictConjCharacter_of_mem ((weil.le y).1 hg), inv_one, one_mul, mul_one, hf _ g m1 m2, B.one]
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace NormalClosureGaloisOverSubfield

theorem galOver_normalClosure₂ {k N : Fld} (h : k ≤ N) : GalOver k (IntermediateField.normalClosure ℚ N Qb) := by
  have : Normal ℚ (IntermediateField.normalClosure ℚ N Qb) := normalClosure.normal ℚ N Qb
  have hm : ∀ (σ : G) (y : Qb), y ∈ IntermediateField.normalClosure ℚ N Qb →
      σ y ∈ IntermediateField.normalClosure ℚ N Qb := fun σ y hy => by
    rw [show σ y = algebraMap (IntermediateField.normalClosure ℚ N Qb) Qb
      (σ.restrictNormal (IntermediateField.normalClosure ℚ N Qb) (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)) from
        (AlgEquiv.restrictNormal_commutes σ _ (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)).symm]
    exact SetLike.coe_mem _
  refine ⟨h.trans (IntermediateField.le_normalClosure N), fun s _ t ht => mem_Gal.2 fun x hx => ?_⟩
  show s (t (s⁻¹ x)) = x
  rw [mem_Gal.1 ht _ (hm _ _ hx)]
  show (s * s⁻¹) x = x
  rw [mul_inv_cancel]; rfl

end NormalClosureGaloisOverSubfield

open NormalClosureGaloisOverSubfield in
theorem existsCMFieldWithFrobenius_holds : ExistsCMFieldWithFrobenius := by
  intro k _ _ P g N d hP hgk hg fN gN d0
  have := hP
  set kp := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp k with hkp
  have kpk : kp ≤ k := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k
  set N' := IntermediateField.normalClosure ℚ N Qb with hN'
  have fN' : FiniteDimensional ℚ N' := inferInstance
  have gN' : GalOver kp N' := galOver_normalClosure₂ (kpk.trans gN.1)
  have NN' : Gal N' ≤ Gal N := Gal_anti (IntermediateField.le_normalClosure N)
  have e1 := PolarisedDeformation.b6b.residueCard_eq_pow_fd kpk hP
  set f := AutomorphicTensorProduct.fd kpk (PolarisedDeformation.pt k P hP).v with hf
  have q2 : 2 ≤ GaloisComparison.qq k P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  have f0 : f ≠ 0 := by
    intro h0; rw [h0, pow_zero] at e1; omega
  have hg' : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq kp P ^ (f * d)) ∈ P := by
    intro x; rw [pow_mul, ← e1]; exact hg x
  have d0' : 0 < f * d := Nat.mul_pos (Nat.pos_of_ne_zero f0) d0
  obtain ⟨Kp, preservesValuationOver, fKp, tKp, frKp, qKp, iKp⟩ :=
    TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds kp P g N' (f * d) hP (Gal_anti kpk hgk) hg' fN' gN' d0'
  rw [pow_mul, ← e1] at qKp
  have : FiniteDimensional ℚ Kp := fKp
  have : FiniteDimensional ℚ (Kp ⊔ k : Fld) := inferInstance
  have : NumberField (Kp ⊔ k : Fld) := nf _
  have cm : IsCMField (Kp ⊔ k : Fld) :=
    LocalLanglandsCorrespondence.fx.isCM_sup_real Kp k fun c hc => PolarisedDeformation.hf.tr_conj ⟨fKp, tKp⟩ hc
  have gK : g ∈ Gal (Kp ⊔ k : Fld) := mem_Gal_sup.2 ⟨frKp.1, hgk⟩
  have Q1 : 1 < GaloisComparison.qq k P ^ d := Nat.one_lt_pow d0.ne' (by omega)
  have qle : GaloisComparison.qq (Kp ⊔ k : Fld) P ≤ GaloisComparison.qq k P ^ d := PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem gK hg Q1
  have e2 := PolarisedDeformation.b6b.residueCard_eq_pow_fd (le_sup_left : Kp ≤ (Kp ⊔ k : Fld)) hP
  have q2K : 2 ≤ GaloisComparison.qq (Kp ⊔ k : Fld) P := GaloisComparison.two_le_residueCard₄ inferInstance hP
  have qge : GaloisComparison.qq Kp P ≤ GaloisComparison.qq (Kp ⊔ k : Fld) P := by
    rw [e2]
    refine Nat.le_self_pow (fun h0 => ?_) _
    rw [e2, h0, pow_zero] at q2K; omega
  have qe : GaloisComparison.qq (Kp ⊔ k : Fld) P = GaloisComparison.qq k P ^ d := le_antisymm qle (qKp ▸ qge)
  refine ⟨Kp ⊔ k, inferInstance, le_sup_right, cm, ⟨gK, fun x => ?_⟩, fun σ hσ => ?_⟩
  · show g • x - x ^ GaloisComparison.qq (Kp ⊔ k : Fld) P ∈ P
    rw [qe]; exact hg x
  · exact NN' (iKp ⟨hσ.1, (mem_Gal_sup.1 hσ.2).1⟩)

end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
