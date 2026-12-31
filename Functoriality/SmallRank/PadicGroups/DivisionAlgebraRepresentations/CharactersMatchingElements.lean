import Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.InducedRepresentation
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem trace_semi {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V] (s : ℂ ≃+* ℂ) (e : V ≃+ V') (he : ∀ (z : ℂ) y, e (z • y) = s z • e y)
    (T : Module.End ℂ V) : FiniteDimensional ℂ V' ∧ ∃ T' : Module.End ℂ V',
      LinearMap.trace ℂ _ T' = s (LinearMap.trace ℂ _ T) ∧ ∀ y, T' (e y) = e (T y) := by
  let b := Module.finBasis ℂ V
  have h' : ∀ (z : ℂ) y, e.symm (z • y) = s.symm z • e.symm y := fun z y => e.injective (by simp [he])
  let b' : Module.Basis _ ℂ V' := .ofEquivFun
    { toFun := fun y i => s (b.repr (e.symm y) i)
      map_add' := fun x y => by ext; simp
      map_smul' := fun z y => by ext; simp [h']
      invFun := fun c => e (b.equivFun.symm fun i => s.symm (c i))
      left_inv := fun y => by simp
      right_inv := fun c => by ext; simp [Finsupp.single_apply] }
  have r : ∀ y i, b'.repr (e y) i = s (b.repr y i) := fun y i => by simp [b']
  have r' : ∀ i, b' i = e (b i) := fun i => b'.ext_elem fun j => by
    rw [r]; simp [Finsupp.single_apply, apply_ite s]
  let T' : Module.End ℂ V' :=
    { toFun := fun y => e (T (e.symm y))
      map_add' := by simp
      map_smul' := fun z y => by simp [h', he] }
  refine ⟨Module.Finite.of_basis b', T', ?_, fun y => by simp [T']⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b']
  simp [Matrix.trace, LinearMap.toMatrix_apply, r', T', r]

section
variable {H H' : Type} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
theorem HasChar.tr {σ : Rp H} {σ' : Rp H'} (Φ : H ≃ₜ* H') (s : ℂ ≃+* ℂ) (e : σ.Y ≃+ σ'.Y)
    (he : ∀ (z : ℂ) y, e (z • y) = s z • e y) (h1 : ∀ᶠ k in 𝓝 1, ∀ y, σ'.π (Φ k) (e y) = e (σ.π k y))
    {g g' c a} (h2 : ∀ y, σ'.π g' (e y) = c • e (σ.π g y)) (h : HasChar σ g a) :
    HasChar σ' g' (c * s a) := by
  obtain ⟨N, hN, h⟩ := h
  have := Filter.inter_mem hN h1
  rw [← map_one Φ.symm] at this
  refine ⟨Φ.symm ⁻¹' _, Φ.symm.continuous.continuousAt.preimage_mem_nhds this, fun J o c' le => ?_⟩
  let J₀ : Subgroup H := J.comap Φ.toMulEquiv.toMonoidHom
  have m : ∀ k ∈ J₀, k ∈ N ∧ ∀ y, σ'.π (Φ k) (e y) = e (σ.π k y) := fun k hk => by
    have := le hk
    rwa [Set.mem_preimage, show Φ.symm (Φ.toMulEquiv.toMonoidHom k) = k from Φ.symm_apply_apply k] at this
  have m' : ∀ k ∈ J, Φ.symm k ∈ J₀ := fun k hk => show Φ (Φ.symm k) ∈ J by rwa [Φ.apply_symm_apply]
  obtain ⟨fd, T, t1, t2⟩ := h J₀ (o.preimage Φ.continuous) (Φ.toHomeomorph.isCompact_preimage.2 c')
    fun k hk => (m k hk).1
  let e₀ : Representation.invariants (σ.π.comp J₀.subtype) ≃+
      Representation.invariants (σ'.π.comp J.subtype) :=
    { toFun := fun y => ⟨e y, fun k => by
        have := (m _ (m' k k.2)).2 y
        rw [Φ.apply_symm_apply] at this
        exact this.trans (congrArg e (y.2 ⟨_, m' k k.2⟩))⟩
      invFun := fun y => ⟨e.symm y, fun k => e.injective (by
        refine ((m k k.2).2 _).symm.trans ?_
        rw [e.apply_symm_apply]; exact y.2 ⟨Φ k, k.2⟩)⟩
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => Subtype.ext (e.map_add _ _) }
  obtain ⟨fd', T', u1, u2⟩ := trace_semi s e₀ (fun z y => Subtype.ext (he z y)) T
  refine ⟨fd', c • T', by rw [map_smul, u1, t1, smul_eq_mul], fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e₀.surjective x
  rw [LinearMap.smul_apply, u2]
  change c • e (T x) - σ'.π g' (e x) ∈ _
  rw [h2, ← smul_sub, ← map_sub]
  refine Submodule.smul_mem _ _ ?_
  have := t2 x
  generalize (T x : σ.Y) - σ.π g x = z at this
  induction this using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, y, rfl⟩ := hz
    exact Submodule.subset_span ⟨Φ k, hk, e y, by rw [map_sub, (m k hk).2]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [he]; exact Submodule.smul_mem _ _ hb

theorem inv_disj [IsTopologicalGroup H] {σ : Rp H} (sm : SymplecticTransfer.Smooth σ.π) (J : Subgroup H)
    (hJ : IsCompact (J : Set H)) {x : σ.Y} (h1 : ∀ k ∈ J, σ.π k x = x)
    (h2 : x ∈ Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = σ.π k y - y}) : x = 0 := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  obtain ⟨m, f, z, e⟩ := Submodule.mem_span_set'.1 h2
  choose k hk y hy using fun i => (z i).2
  let U : Subgroup J :=
    { carrier := {k | ∀ i, σ.π k (y i) = y i}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb i => by simp [hb i, ha i]
      inv_mem' := fun {a} ha i => by
        conv_lhs => rw [← ha i]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  have ho : IsOpen (U : Set J) := by
    have : (U : Set J) = ⋂ i, Subtype.val ⁻¹' {k | σ.π k (y i) = y i} := by ext; simp [U]
    rw [this]; exact isOpen_iInter_of_finite fun i => (sm _).preimage continuous_subtype_val
  have := U.quotient_finite_of_isOpen ho
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let _ := Fintype.ofFinite (J ⧸ U.normalCore)
  let A : Module.End ℂ σ.Y := ∑ c : J ⧸ U.normalCore, σ.π c.out
  have a1 : A x = (Fintype.card (J ⧸ U.normalCore) : ℂ) • x := by
    simp [A, LinearMap.sum_apply, h1, Nat.cast_smul_eq_nsmul]
  have a2 : ∀ i, A (z i) = 0 := fun i => by
    rw [hy, map_sub, sub_eq_zero]
    simp only [A, LinearMap.sum_apply]
    rw [← Equiv.sum_comp (Equiv.mulRight ((⟨k i, hk i⟩ : J) : J ⧸ U.normalCore)) fun c => σ.π c.out (y i)]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.normalCore (c.out * ⟨k i, hk i⟩)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hu
    simp [hu, U.normalCore_le u.2 i]
  rw [← e, map_sum] at a1
  simpa [a2, e] using a1.symm

theorem HasChar.uniq {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {σ : Rp (AutomorphicComparison.GLv (Fin n) v)}
    (sm : SymplecticTransfer.Smooth σ.π) {g a b} (h : HasChar σ g a) (h' : HasChar σ g b) : a = b := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', hN', h'⟩ := h'
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (Filter.inter_mem hN hN')
  obtain ⟨-, T, rfl, t⟩ := h _ (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) fun k hk => (hm k hk).1
  obtain ⟨-, T', rfl, t'⟩ := h' _ (SymplecticTransfer.principalCongruenceSubgroupGL_open m) (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) fun k hk => (hm k hk).2
  congr 1
  ext x
  exact sub_eq_zero.1 (inv_disj sm _ (SymplecticTransfer.principalCongruenceSubgroupGL_compact m) (fun k hk => (T x - T' x).2 ⟨k, hk⟩)
    (by simpa using sub_mem (t x) (t' x)))

end

section
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem dvd_of_separable_dvd_charpoly_of_aeval_eq_zero (M : Matrix ι ι K) {p r : K[X]} (hp : p.Separable) (h : p ∣ M.charpoly)
    (hr : aeval M r = 0) : p ∣ r := by
  let f := algebraMap K (AlgebraicClosure K)
  by_cases r0 : r = 0
  · simp [r0]
  rw [← map_dvd_map' f]
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots hp.map.ne_zero ((Multiset.le_iff_subset
    (nodup_roots hp.map)).2 fun μ hμ => ?_)
  have a : μ ∈ spectrum _ (M.map f) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by
    rw [Matrix.charpoly_map]; exact (isRoot_of_mem_roots hμ).dvd (Polynomial.map_dvd f h))
  have b := spectrum.subset_polynomial_aeval (M.map f) (r.map f) ⟨μ, a, rfl⟩
  have c : aeval (M.map f) (r.map f) = 0 := by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply ((Algebra.ofId K _).mapMatrix (m := ι)) M r).trans (by rw [hr, map_zero])
  rw [c] at b
  refine (mem_roots (by simpa using r0)).2 (by_contra fun n0 => ?_)
  exact spectrum.mem_iff.1 b (by simpa using (Ne.isUnit n0).map (algebraMap _ (Matrix ι ι _)))
theorem sep_inv (g : GL ι K) [CharZero K] (h : g.val.charpoly.Separable) : g⁻¹.val.charpoly.Separable := by
  refine PerfectField.separable_iff_squarefree.2 fun r ⟨t, ht⟩ => ?_
  have e := Matrix.charpoly_inv g⁻¹.val (Units.isUnit _)
  rw [← Matrix.coe_units_inv, inv_inv, ← Matrix.reverse_charpoly, ht, reverse_mul_of_domain,
    reverse_mul_of_domain] at e
  have u := h.squarefree r.reverse (e ▸ (dvd_mul_right _ _).mul_left _)
  have r0 : r.coeff 0 ≠ 0 := fun c => by
    have := Matrix.det_eq_sign_charpoly_coeff g⁻¹.val
    rw [ht] at this
    simp only [mul_coeff_zero, c, zero_mul, mul_zero] at this
    exact g⁻¹.det_ne_zero this
  have := natDegree_eq_zero_of_isUnit u
  rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr r0), tsub_zero] at this
  rw [eq_C_of_natDegree_eq_zero this]
  exact isUnit_C.2 r0.isUnit
variable {D : Type} [Ring D] [Algebra K D] [FiniteDimensional K D] {n : ℕ}
theorem IsPrd.dvd {x : D} {p r : K[X]} (hn : 0 < n) (h : IsPrd n K x p) (hp : p.Separable)
    (hr : aeval x r = 0) : p ∣ r := by
  let b := Module.finBasis K D
  refine dvd_of_separable_dvd_charpoly_of_aeval_eq_zero (Algebra.leftMulMatrix b x) hp ?_ (by rw [aeval_algHom_apply, hr, map_zero])
  rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  exact (dvd_pow_self p hn.ne').trans (dvd_of_eq h.2)
theorem IsPrd.deg {x : D} {p : K[X]} (h : IsPrd n K x p) : n * p.natDegree = Module.finrank K D := by
  rw [← h.1.natDegree_pow, h.2, LinearMap.charpoly_natDegree]
theorem inv_poly {p : K[X]} (h0 : p.coeff 0 ≠ 0) {A : Type} [Ring A] [Algebra K A] (g : Aˣ)
    (h : aeval (g : A) p = 0) : ((g⁻¹ : Aˣ) : A) = aeval (g : A) (C (-(p.coeff 0)⁻¹) * p.divX) := by
  rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [map_mul, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc, h, ← map_neg, ← map_mul]
  simp [h0]
end

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) {g : AutomorphicComparison.GLv (Fin n) w} {g' : (LocalAlgebraAt B w)ˣ}
theorem Match.dim (h : Match g g') : Module.finrank E B = n ^ 2 := by
  have := h.2.deg
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Module.finrank_baseChange] at this
  rw [← this, sq]
include N
theorem natDegree_eq_of_isPrd_local (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {x : LocalAlgebraAt B w} {q} (h : IsPrd n (Ew E w) x q) :
    q.natDegree = n := by
  have := h.deg
  rw [Module.finrank_baseChange, hd, sq] at this
  exact Nat.eq_of_mul_eq_mul_left hn this
theorem Match.of (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (h : g.val.charpoly.Separable)
    (h' : ∀ r, aeval (g' : LocalAlgebraAt B w) r = 0 → g.val.charpoly ∣ r) : Match g g' := by
  obtain ⟨q, hq⟩ := N.ex _ (g' : LocalAlgebraAt B w)
  refine ⟨h, ?_⟩
  rwa [← eq_of_monic_of_dvd_of_natDegree_le g.val.charpoly_monic hq.1 (h' q (N.root _ _ q hq))
    (by simp [natDegree_eq_of_isPrd_local N hn hd hq])]
theorem Match.det (h : Match g g') : g.val.det = reducedNorm₂ n (Ew E w) (g' : LocalAlgebraAt B w) := by
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero N h.2, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
theorem Match.inv (hn : 0 < n) (h : Match g g') : Match g⁻¹ g'⁻¹ := by
  have h0 : g.val.charpoly.coeff 0 ≠ 0 := fun c => g.det_ne_zero (by
    rw [Matrix.det_eq_sign_charpoly_coeff, c, mul_zero])
  refine .of N hn h.dim (sep_inv g h.1) fun r hr => dvd_of_separable_dvd_charpoly_of_aeval_eq_zero _ (sep_inv g h.1) dvd_rfl ?_
  rw [inv_poly h0 g' (N.root _ _ _ h.2), ← aeval_comp] at hr
  obtain ⟨t, ht⟩ := h.2.dvd hn h.1 hr
  rw [inv_poly h0 g (Matrix.aeval_self_charpoly _), ← aeval_comp, ht, map_mul, Matrix.aeval_self_charpoly,
    zero_mul]
end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open MeasureTheory
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {w u : Pl E}
variable (e : Ew E w ≃+* Ew E u) (he : ∀ x, Valued.v (e x) = Valued.v x)
noncomputable def conjInverseTransposeEquiv : AutomorphicComparison.GLv (Fin n) w ≃ₜ* AutomorphicComparison.GLv (Fin n) u where
  toFun g := SymplecticTransfer.starGL (Matrix.GeneralLinearGroup.map e.toRingHom g)
  invFun g := SymplecticTransfer.starGL (Matrix.GeneralLinearGroup.map e.symm.toRingHom g)
  left_inv g := by dsimp only; rw [SymplecticTransfer.map_starGL, SymplecticTransfer.starGL_starGL]; ext; simp
  right_inv g := by dsimp only; rw [SymplecticTransfer.map_starGL, SymplecticTransfer.starGL_starGL]; ext; simp
  map_mul' g h := by rw [map_mul, SymplecticTransfer.starGL_mul]
  continuous_toFun := SymplecticTransfer.starGL_cont.comp (SymplecticTransfer.glMap_cont (cont_of_v e.toAddMonoidHom fun x => (he x).le))
  continuous_invFun := SymplecticTransfer.starGL_cont.comp (SymplecticTransfer.glMap_cont (cont_of_v e.symm.toAddMonoidHom fun x => by
    rw [← he]; simp))
theorem charpoly_conjInverseTransposeEquiv_inv (g : AutomorphicComparison.GLv (Fin n) w) : (conjInverseTransposeEquiv e he g)⁻¹.val.charpoly = g.val.charpoly.map e := by
  change ((g.val.map e)ᵀ.submatrix Fin.revPerm.symm Fin.revPerm.symm).charpoly = _
  rw [← Matrix.reindex_apply, Matrix.charpoly_reindex, Matrix.charpoly_transpose]
  exact Matrix.charpoly_map _ e.toRingHom
end

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
theorem localDagger_aeval (C : AdConj E) {w u : Pl E} (h : conjPlace E w = u) (e : Ew E w →+* Ew E u)
    (he : ∀ a, cw C h a = e a) (x : LocalAlgebraAt B w) (r : (Ew E w)[X]) :
    localDagger C h (aeval x r) = aeval (localDagger C h x) (r.map e) := by
  have p : ∀ m : ℕ, localDagger C h (x ^ m) = localDagger C h x ^ m := fun m => by
    induction m with
    | zero => simpa using localDagger_one C h
    | succ m ih => rw [pow_succ, localDagger_mul, ih, pow_succ']
  induction r using Polynomial.induction_on' with
  | add p q a b => simp [a, b]
  | monomial m a => 
    rw [map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, localDagger_smul, p, he]

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL
theorem ex_cpow {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : c ≠ 0) : ∃ z : ℂ, ∀ k : ℤ, (q : ℂ) ^ ((k : ℂ) * z) = c ^ k := by
  have l : Complex.log q ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]; exact_mod_cast (Real.log_pos hq).ne'
  refine ⟨Complex.log c / Complex.log q, fun k => ?_⟩
  rw [Complex.cpow_int_mul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q ≠ 0)),
    mul_div_cancel₀ _ l, Complex.exp_log hc]
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)}
theorem v_unit (u : (Ew E w)ˣ) : ∃ k : ℤ, Valued.v (u : Ew E w) = WithZero.exp k :=
  ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 u.ne_zero)).symm⟩
theorem good_aut {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {σ σ' : Rp H}
    {s : ℂ ≃+* ℂ} (h : IsConjugateRep s σ σ') (G : σ.Good) : σ'.Good := by
  obtain ⟨e, h1, h2⟩ := h
  have : RingHomSurjective s.toRingHom := ⟨s.surjective⟩
  exact AutomorphicRepresentationsGL.Loc.good_of G (σ := s.toRingHom) ⟨⟨e, e.map_add⟩, h1⟩ e.bijective id continuous_id
    Function.surjective_id rfl 1 (by simp) (by simp) fun g y => by rw [Pi.one_apply, one_smul]; exact (h2 g y).symm
theorem good_iso (h : IsIsomorphicRep σ σ') (G : σ.Good) : σ'.Good := good_aut (isConjugateRep_refl_of_iso h) G
theorem tw_iso (h : IsIsomorphicRep σ σ') (z) : IsIsomorphicRep (σ.tw z) (σ'.tw z) :=
  let ⟨e, h⟩ := h; ⟨e, fun g y => (e.map_smul _ _).trans (congrArg _ (h g y))⟩
theorem tw_tw (z : ℂ) : IsIsomorphicRep σ ((σ.tw (-z)).tw z) := ⟨.refl _ _, fun g y => by
  change σ.π g y = (‖g.val.det‖ : ℂ) ^ z • (‖g.val.det‖ : ℂ) ^ (-z) • σ.π g y
  rw [smul_smul, ← Complex.cpow_add _ _ (by simpa using g.det_ne_zero)]; simp⟩
end

theorem eq_zero_of_not_mem_weilGroup (x : Pt) (φ : WeilDeligneTheory.Par x) (t) {g} (h : g ∉ x.W) : Z x φ t g = 0 :=
  (by simp [Z_apply, TwistedIrreducibleInvariant, BoundedIrreducibleWeilCharacter.not_mem _ h] : ∀ φ : Multiset (IrrF x × ℝ), Z x φ t g = 0) φ
theorem Z1 {x : Pt} {φ : WeilDeligneTheory.Par x} {a j s} (h : φ = {((a, j), s)}) (t g) :
    Z x φ t g = a.1 g * nrm x.k x.P s g * sg j t := h ▸ congrFun (congrFun (Z_single x ((a, j), s)) t) g
structure LF : Prop where
  lp : LocalGLRepresentationTheorems
  x : AutomorphicRepresentationsGL.T.LocalLanglandsCompatibilities
  w : WeilDeligneTheory.T.Weil
namespace LF
variable (A : LF) {x : Pt} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) x.v)}
include A
theorem isRec (x : Pt) : IsRec x (rec' x) := (Classical.epsilon_spec A.lp.ht).1 x
theorem iso (G : σ.Good) (h : IsIsomorphicRep σ σ') : rec' x _ σ = rec' x _ σ' :=
  (A.isRec x).iso _ _ (.refl _) _ _ G h
theorem good (G : σ.Good) (z) : (σ.tw z).Good := ((A.x x).1 _ σ z G).1
theorem Z_tw (G : σ.Good) (z t g) :
    Z x (rec' x _ (σ.tw z)) t g = Z x (rec' x _ σ) t g * nrm x.k x.P z g := by
  have h : IsSmoothCharacterBounded False x.k x.P 1 (WeilDeligneTheory.triv x.W * nrm x.k x.P z) :=
    ((show IsUnramifiedIrreducible (trivialIrreducibleWeilCharacter x.k x.P) from fun g hg => trivialIrreducibleWeilCharacter_apply ((A.w.le x).1 hg)).isB.isWeilCharacter₂ |> isWeilCharacter_iff.1).tw A.w
      False.elim
  rw [((A.x x).1 _ σ z G).2, z_tenP A.w, mul_comm (nrm _ _ _), invariant_parameterOfCharacter A.w x h]
  by_cases hg : g ∈ x.W
  · rw [Pi.mul_apply, show WeilDeligneTheory.triv x.W g = 1 from trivialIrreducibleWeilCharacter_apply hg, one_mul]
  · rw [eq_zero_of_not_mem_weilGroup x _ t hg, zero_mul, zero_mul]
theorem parameterCharacter_rec_twist (G : σ.Good) (z g) :
    chP x (rec' x _ (σ.tw z)) g = chP x (rec' x _ σ) g * nrm x.k x.P z g := by
  rw [parameterCharacter_eq_invariant A.w, parameterCharacter_eq_invariant A.w, A.Z_tw G]
theorem single (G : σ.Good) {a j s} (h : rec' x _ σ = {((a, j), s)}) (z : ℂ) :
    ∃ a' : BoundedIrreducibleWeilCharacter x.k x.P, a'.1 = a.1 * nrm x.k x.P (z.im * Complex.I) ∧
      rec' x _ (σ.tw z) = {((a', j), s + z.re)} := by
  refine ⟨⟨_, isIrr_tw A.w a (by simp)⟩, rfl, Z_inj A.w x ?_⟩
  funext t g
  rw [A.Z_tw G, Z1 h]
  refine Eq.trans ?_ (Z1 rfl t g).symm
  have := congrFun (nrm_add A.w x z.re (z.im * Complex.I)) g
  rw [z.re_add_im] at this
  simp only [this, Complex.ofReal_add, nrm_add A.w, Pi.mul_apply]; ring
theorem ess (hn : 0 < n) : EssSq σ ↔ σ.Good ∧ ∃ a, rec' x _ σ = {a} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun ⟨δ, r, h⟩ => ?_, fun ⟨G, ⟨⟨a, j⟩, s⟩, h⟩ => ?_⟩
  · have G : (AutomorphicComparison.squareIntegrableRep δ).Good := ⟨δ.smooth, δ.irr⟩
    obtain ⟨⟨a, j⟩, ha⟩ := (A.lp.z93 x _ _ this G).1 ⟨δ, .refl _ _, fun _ _ => rfl⟩
    obtain ⟨b, -, hb⟩ := A.single G ha r
    exact ⟨good_iso (repIso_symm₇ h) (A.good G r), _, (A.iso (A.good G r) (repIso_symm₇ h)).symm.trans hb⟩
  · obtain ⟨b, -, hb⟩ := A.single G h (-s)
    obtain ⟨δ, hδ⟩ := (A.lp.z93 x _ _ this (A.good G _)).2 ⟨(b, j), hb.trans (by simp; rfl)⟩
    exact ⟨δ, s, repIso_trans₆ (tw_tw s) (tw_iso hδ s)⟩
theorem ex_nrm (x : Pt) {c : ℂ} (hc : c ≠ 0) : ∃ z, ∀ g, nrm x.k x.P z g = c ^ deg x.k x.P g := by
  obtain ⟨z, hz⟩ := ex_cpow (q := x.q) (by exact_mod_cast (A.w.phi x).2.2.1) hc
  exact ⟨z, fun g => by simpa [nrm] using hz _⟩
theorem unr {a : BoundedIrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedIrreducible a) : ∃ z, ∀ g ∈ x.W, a.1 g = nrm x.k x.P z g := by
  obtain ⟨z, hz⟩ := A.ex_nrm x (c := (a.1 (Phi x.k x.P))⁻¹) (inv_ne_zero fun c => by
    simpa [c] using h.norm A.w)
  exact ⟨z, fun g hg => by rw [h.val A.w x hg, hz, inv_zpow']⟩
end LF

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions Matrix WeilDeligneTheory SymplecticTransfer
open AutomorphicComparison (Rp GLv)

namespace DefiniteUnitaryGroup
variable {x : Pt} {n : ℕ}

theorem sat_card (i : Fin n) : (Finset.univ.filter fun a => i < a).card +
    (Finset.univ.filter fun a => a < i).card + 1 = n := by
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
  have := i.2; omega

theorem sat_seg (t : ℝ) : seg x 0 t = nrm x.k x.P t := by simp [seg]

theorem sum_satake_eq_parameterCharacter_frobenius (hW : T.Weil) {φ : Par x} (h : SymmetricPowerDeduction.Loc.Unr φ) :
    (SymmetricPowerDeduction.Loc.sat φ).sum = chP x φ (Phi x.k x.P) := by
  refine Eq.trans ?_ ((map_multiset_sum (Pi.evalAddMonoidHom (fun _ : G => ℂ) (Phi x.k x.P)) _).trans
    (congrArg _ (Multiset.map_map _ _ _))).symm
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  change a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(a.2 : ℂ)) = a.1.1.1 _ * seg x a.1.2 a.2 _
  rw [(h a ha).1, sat_seg, nrm, (hW.phi x).2.1]; simp

end DefiniteUnitaryGroup
end
