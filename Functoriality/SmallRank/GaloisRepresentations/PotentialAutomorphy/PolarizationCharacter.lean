import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.OpenSubgroups
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.ActionOnConstants
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
section
set_option linter.unusedSectionVars false
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity
noncomputable section
namespace TotallyRealModularity.D.t

theorem over_unique₂ {g : GK} {σ τ : G} (h : Over g σ) (h' : Over g τ) : σ = τ :=
  AlgEquiv.ext fun x => constant_inj₂ ((h x).symm.trans (h' x))
theorem Gal_mul_l (a b : ℕ) {σ : G} (h : σ ∈ Gal (cyc (a * b))) : σ ∈ Gal (cyc a) :=
  mem_Gal_cyc fun z hz => fix_root h (by rw [pow_mul, hz, one_pow])
theorem Gal_mul_r (a b : ℕ) {σ : G} (h : σ ∈ Gal (cyc (a * b))) : σ ∈ Gal (cyc b) :=
  Gal_mul_l b a (by rwa [mul_comm])
theorem cast_u {N : ℕ} (h : 0 < N) : ((N - 1 : ℕ) : ZMod N) = -1 := by
  rw [Nat.cast_sub h]; simp
variable {N p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}
theorem om_one_of_mem_gal_cyc (hN : RankTwoDworkParameters N) {σ : G} (hσ : σ ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N σ 1 := fun z hz => by
  have : Fact (1 < N) := ⟨by have := hN.2; omega⟩
  rw [ZMod.val_one, pow_one]
  exact fix_root hσ hz
theorem gm0 (hN : RankTwoDworkParameters N) {g : GK} (hg : IsOverCyclotomicGalois N g) : ScalesParameterByRootOfUnity N 2 (N - 1) g := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  exact ⟨σ, 1, z, ho, ⟨0, two_pos, by simp⟩, om_one_of_mem_gal_cyc hN hσ, hz, ht⟩
theorem rhob_one₃ (F : RankTwoDworkFamily N p j J) (hN : RankTwoDworkParameters N) : F.rhob 1 = 1 := by
  have := F.mul 1 1 (gm0 hN (Gm_one N)) (gm0 hN (Gm_one N))
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm
theorem two_ne (hp : p ≠ 2) : (2 : kl p) ≠ 0 := fun h => by
  have := (CharP.cast_eq_zero_iff (kl p) p 2).1 (by exact_mod_cast h)
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)

theorem lam_geo (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (hN : RankTwoDworkParameters N) (lam : GK → (kl p)ˣ)
    (l1 : ∀ g g', IsOverCyclotomicGalois N g → IsOverCyclotomicGalois N g' → lam (g * g') = lam g * lam g')
    (l2 : ∃ S : Finset Kb, ∀ g, IsOverCyclotomicGalois N g → (∀ y ∈ S, g y = y) → lam g = 1)
    (l3 : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G), t0 ^ N ≠ 1 → IsOverCyclotomicGalois N g →
        MoretBaillyTheory.DecOn q g Set.univ σ' → ActsOnRootsOfUnityByPow p σ' 1 → lam g = 1) {h : GK} (hh : Geo h) : lam h = 1 := by
  have hN0 : 0 < N := by have := hN.2; omega
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let K : Fld := cyc (N * p)
  have : FiniteDimensional ℚ K := MonodromyTraceIdentity.fd_cyc (Nat.mul_pos hN0 hp0)
  have : NumberField K := ⟨⟩
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  have : IsAlgClosure K Qb := ⟨inferInstance, inferInstance⟩
  obtain ⟨S⟩ := DworkFamily.R.sig K
  have hm : ∀ g : DworkFamily.R.FunctionFieldGaloisGroup K, IsOverCyclotomicGalois N g.1 := fun g => ⟨S.σ g, Gal_mul_l _ _ (S.mem g), S.act g, 1, one_pow _, by
    have := g.2 X
    rw [Polynomial.map_X] at this
    rw [constant_one₃, one_mul]; exact this⟩
  let ψ : DworkFamily.R.FunctionFieldGaloisGroup K →* (kl p)ˣ := MonoidHom.mk' (fun g => lam g.1) fun a b => l1 _ _ (hm a) (hm b)
  obtain ⟨T, hT⟩ := l2
  have := DworkFamily.R.fi K ψ.ker ⟨T, fun g hg => hT _ (hm g) hg⟩
  have : Finite (DworkFamily.R.FunctionFieldGaloisGroup K ⧸ ψ.ker) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨a, q, h1, -, h3⟩ := hi K Qb _ (QuotientGroup.mk' ψ.ker)
    ⟨T, fun g hg => (QuotientGroup.eq_one_iff g).2 (hT _ (hm g) hg)⟩ (X ^ N - C 1) (X_pow_sub_C_ne_zero hN0 1)
  obtain ⟨g, g1, g2⟩ := h3 _ ⟨⟨h, fun r => geo_pol hh _⟩, rfl⟩
  have g3 : g⁻¹ * ⟨h, fun r => geo_pol hh _⟩ ∈ ψ.ker := QuotientGroup.eq.1 g2
  have g4 : ψ g = 1 := by
    refine l3 _ q g.1 (S.σ g) (fun e => h1 ?_) (hm g) ⟨g1, fun c _ => S.act g c⟩ fun z hz => ?_
    · rw [← map_pow, ← map_one (algebraMap K Qb)] at e
      simp [(algebraMap K Qb).injective e]
    · rw [ZMod.val_one, pow_one]; exact fix_root (Gal_mul_r _ _ (S.mem g)) hz
  rw [MonoidHom.mem_ker, map_mul, map_inv, g4, inv_one, one_mul] at g3
  exact g3

theorem lam_eq (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (F : RankTwoDworkFamily N p j J) (hN : RankTwoDworkParameters N) (hp : p ≠ 2) : ∃ lam : GK → (kl p)ˣ,
    (∀ g g', ScalesParameterByRootOfUnity N 2 (N - 1) g → ScalesParameterByRootOfUnity N 2 (N - 1) g' → lam (g * g') = lam g * lam g') ∧
    (∀ g σ, ScalesParameterByRootOfUnity N 2 (N - 1) g → Over g σ → (lam g : kl p) * om p σ ^ (N - 2) = 1) ∧
    ∀ g, ScalesParameterByRootOfUnity N 2 (N - 1) g → (F.rhob g).val.trace = (lam g : kl p) * (F.rhob g)⁻¹.val.trace := by
  have hN0 : 0 < N := by have := hN.2; omega
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨lam, l1, -, l3, l4⟩ := F.polG 1 1 (-1) (fun _ => rfl) ⟨1, one_lt_two, by rw [cast_u hN0, pow_one]⟩
    (by rw [neg_neg]; exact om_one_of_mem_gal_cyc hN (one_mem _)) rfl
  simp only [one_mul, inv_one, mul_one] at l4
  have G0 := fun g (hg : IsOverCyclotomicGalois N g) => gm0 hN hg
  have hgeo : ∀ h, Geo h → lam h = 1 := fun h hh => by
    refine lam_geo hi hN lam (fun g g' a b => l1 g g' (G0 _ a) (G0 _ b)) ?_ (fun t0 q g σ' a b c d => ?_) hh
    · obtain ⟨S, hS⟩ := F.cont
      refine ⟨S, fun g hg hf => Units.ext ?_⟩
      have h1 := l4 g (G0 _ hg)
      rw [hS g 1 (G0 _ hg) (G0 _ (Gm_one N)) hf, rhob_one₃ F hN] at h1
      simp only [inv_one, Units.val_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at h1
      exact (mul_left_eq_self₀.1 h1.symm).resolve_right (two_ne hp)
    · have := l3 t0 q g σ' 1 (Or.inr a) (G0 _ b) c d
      rw [ZMod.val_one] at this
      exact Units.ext (by simpa using this)
  refine ⟨lam, l1, fun g σ hg ho => ?_, l4⟩
  obtain ⟨σ', a, z, ho', ha, hO, hz, ht⟩ := id hg
  obtain rfl := over_unique₂ ho ho'
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨g', h1, h2, h3, -⟩ := exists_decomposition_elt_scaling p0 σ z (fun e => by simp [e, hN0.ne'] at hz) (by simp)
  have hg' : ScalesParameterByRootOfUnity N 2 (N - 1) g' := ⟨σ, a, z, h1, ha, hO, hz, h2⟩
  have hgeo' := geo_of h1 ho h2 ht
  obtain ⟨r, hr⟩ := exists_pow_act hp0 σ
  have h4 := l3 0 p0 g' σ (r : ZMod p) (Or.inl rfl) hg' h3 fun z hz => by rw [pow_val hp0 hz]; exact hr z hz
  have h5 : lam g = lam g' := by
    rw [← mul_inv_cancel_left g' g, l1 _ _ hg' (G0 _ (Geo_gm hgeo')), hgeo _ hgeo', mul_one]
  rw [h5, ← TwistedCountIntegrality.coe_modCyclotomicCharacterUnit, TwistedCountIntegrality.modCyclotomicCharacter_eq_of_action hr, ← h4, ZMod.val_natCast, CharP.cast_eq_mod (kl p) p r]

theorem tr_inv {k : Type} [Field k] (g : GL (Fin 2) k) : g⁻¹.val.trace * g.val.det = g.val.trace := by
  have h : g⁻¹.val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h00 := congr_fun (congr_fun h 0) 0
  have h01 := congr_fun (congr_fun h 0) 1
  have h10 := congr_fun (congr_fun h 1) 0
  have h11 := congr_fun (congr_fun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero] at h00 h01 h10 h11
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  linear_combination g.val 1 1 * h00 - g.val 1 0 * h01 + g.val 0 0 * h11 - g.val 0 1 * h10

theorem det_eq (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (F : RankTwoDworkFamily N p j J) (hN : RankTwoDworkParameters N) (hp : p ≠ 2) {g : GK} {σ : G}
    (hg : ScalesParameterByRootOfUnity N 2 (N - 1) g) (ho : Over g σ) (ht : (F.rhob g).val.trace ≠ 0) :
    (F.rhob g).val.det * om p σ ^ (N - 2) = 1 := by
  obtain ⟨lam, -, l2, l3⟩ := lam_eq hi F hN hp
  have h1 := l3 g hg
  have h2 := tr_inv (F.rhob g)
  have h3 : (F.rhob g).val.det = lam g := mul_left_cancel₀ ht (by
    linear_combination (F.rhob g).val.det * h1 + (lam g : kl p) * h2)
  rw [h3]; exact l2 g σ hg ho
end TotallyRealModularity.D.t
end
end
section
set_option linter.unusedSectionVars false
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity
noncomputable section
namespace TotallyRealModularity.D.t

section mat
variable {k : Type} [Field k] {A B B' : GL (Fin 2) k}
def IsAntidiagonalMatrix (A : GL (Fin 2) k) : Prop := A.val 0 0 = 0 ∧ A.val 1 1 = 0
theorem Dgl_iff_offDiag_eq_zero : IsDiagonalGL A ↔ A.val 0 1 = 0 ∧ A.val 1 0 = 0 :=
  ⟨fun h => ⟨h 0 1 (by decide), h 1 0 (by decide)⟩, fun h i l hil => by
    fin_cases i <;> fin_cases l <;> simp_all⟩
theorem IsAntidiagonalMatrix.nd (h : IsAntidiagonalMatrix A) : ¬ IsDiagonalGL A := fun h' => Dgl_ne h' 0 h.1
theorem mul_e (A B : GL (Fin 2) k) (i l) : (A * B).val i l = A.val i 0 * B.val 0 l + A.val i 1 * B.val 1 l := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem da (h : IsDiagonalGL A) (h' : IsAntidiagonalMatrix B) : IsAntidiagonalMatrix (A * B) := by
  rw [Dgl_iff_offDiag_eq_zero] at h; simp [IsAntidiagonalMatrix, mul_e, -Units.val_mul, h.1, h.2, h'.1, h'.2]
theorem ad (h : IsAntidiagonalMatrix A) (h' : IsDiagonalGL B) : IsAntidiagonalMatrix (A * B) := by
  rw [Dgl_iff_offDiag_eq_zero] at h'; simp [IsAntidiagonalMatrix, mul_e, -Units.val_mul, h.1, h.2, h'.1, h'.2]
theorem aa (h : IsAntidiagonalMatrix A) (h' : IsAntidiagonalMatrix B) : IsDiagonalGL (A * B) := by
  rw [Dgl_iff_offDiag_eq_zero]; simp [mul_e, -Units.val_mul, h.1, h.2, h'.1, h'.2]
theorem IsAntidiagonalMatrix.ne (h : IsAntidiagonalMatrix A) : A.val 0 1 ≠ 0 ∧ A.val 1 0 ≠ 0 := by
  have := Dgl_ne (aa h h) 0
  rw [mul_e, h.1, zero_mul, zero_add] at this
  exact mul_ne_zero_iff.1 this
theorem swap (h : IsAntidiagonalMatrix A) (hB : IsDiagonalGL B) (hB' : IsDiagonalGL B') (e : A * B' = B * A) : diagonalEntryUnit B' 0 = diagonalEntryUnit B 1 := by
  have h1 : (A * B').val 1 0 = (B * A).val 1 0 := by rw [e]
  rw [Dgl_mul_apply hB, Dgl_mul_apply' hB'] at h1
  apply Units.ext
  rw [coe_diagonalEntryUnit hB, coe_diagonalEntryUnit hB']
  exact mul_left_cancel₀ h.ne.2 (by rw [h1, mul_comm])
end mat

variable {N p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : RankTwoDworkFamily N p j J)
def ro (X0 : GL (Fin 2) (kl p)) (g : GK) : GL (Fin 2) (kl p) := X0⁻¹ * F.rhob g * X0
structure Cx (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin 2) (kl p)) : Prop where
  pr : RankTwoDworkParameters N
  hp : ¬ p ∣ 2 * N
  at0 : IsAdaptedBasisAtZero F p0 X0
  mn : ∀ g, IsOverCyclotomicGalois N g → IsDiagonalGL (ro F X0 g) ∨ IsAntidiagonalMatrix (ro F X0 g)
  ex : ∃ g, Geo g ∧ (ro F X0 g).val 0 0 = 0
variable {F} {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin 2) (kl p)} (c : Cx F p0 X0)
include c
theorem Cx.pN : ¬ p ∣ N := fun h => c.hp (h.mul_left 2)
theorem Cx.p2 : p ≠ 2 := fun h => c.hp (h ▸ Dvd.intro _ rfl)
theorem Cx.N0 : 0 < N := by have := c.pr.2; omega
theorem Cx.odd : Odd N := c.pr.1.odd
theorem conjugatedRep_mul {g h : GK} (hg : IsOverCyclotomicGalois N g) (hh : IsOverCyclotomicGalois N h) : ro F X0 (g * h) = ro F X0 g * ro F X0 h := by
  unfold ro
  rw [F.mul _ _ (gm0 c.pr hg) (gm0 c.pr hh), conj_mul_generalLinear]
theorem exists_finset_fixing_imp_ro_eq_one : ∃ S : Finset Kb, ∀ g, IsOverCyclotomicGalois N g → (∀ y ∈ S, g y = y) → ro F X0 g = 1 := by
  obtain ⟨S, hS⟩ := F.cont
  refine ⟨S, fun g hg hf => ?_⟩
  unfold ro
  rw [hS g 1 (gm0 c.pr hg) (gm0 c.pr (Gm_one N)) hf, rhob_one₃ F c.pr, mul_one, inv_mul_cancel]
theorem diagonal_reduction_zero_fibre {σ : G} (hσ : σ ∈ Gal (cyc N)) : IsDiagonalGL (rd (F.V0 σ 1)) := by
  have hN := c.N0
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨e, he, hv⟩ := F.v0z
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  refine isDiagonalGL_of_commute_diagonal (fun a b hab => ?_) (reduced_root_of_unity_action_eq_diagonal F hN hv hζ.pow_eq_one) ?_
  · have h1 := (isPrimitiveRoot_rootReduction j hN c.pN hζ).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab
    have h3 := he.mul_left_cancel (ZMod.val_injective N h1)
    have h4 := pow_injOn_Iio_orderOf (x := ((N - 1 : ℕ) : ZMod N))
    rw [c.pr.1.ord] at h4
    exact Fin.ext (h4 a.2 b.2 h3)
  · rw [← map_mul, ← map_mul, ← V_split F hσ hζ.pow_eq_one, ← V_split' F hσ hζ.pow_eq_one]
theorem ro_eq_rd_V0_of_Stb {g : GK} {σ : G} {z : Qb} (hg : IsOverCyclotomicGalois N g) (ho : Over g σ) (hs : StabilisesValuationRing₂ p0.O g) (ht : g tt = kc z * tt) :
    ro F X0 g = rd (F.V0 σ z) := by
  unfold ro
  rw [c.at0 g σ z (gm0 c.pr hg) ⟨hs, fun x _ => ho x⟩ ht]
  group
theorem dc0 {σ : G} (hσ : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) :
    ∃ g : GK, Over g σ ∧ g tt = kc z * tt ∧ IsOverCyclotomicGalois N g ∧ (∀ x ∈ p0.O, p0.π (g x) = σ (p0.π x)) ∧
      ro F X0 g = rd (F.V0 σ z) := by
  obtain ⟨g, ho, ht, hd, hπ⟩ := exists_decomposition_elt_scaling p0 σ z (fun e => by simp [e, c.N0.ne'] at hz) (by simp)
  have hg : IsOverCyclotomicGalois N g := ⟨σ, hσ, ho, z, hz, ht⟩
  exact ⟨g, ho, ht, hg, hπ, ro_eq_rd_V0_of_Stb c hg ho hd.1 ht⟩
theorem ro_eq_one_of_Stb_of_pow_ne_one {a : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ a) (ha0 : a ≠ 0) (ha : a ^ N ≠ 1) {h : GK} (hg : IsOverCyclotomicGalois N h) (hh : Over h 1)
    (hs : StabilisesValuationRing₂ q.O h) : ro F X0 h = 1 := by
  obtain ⟨X, hX⟩ := F.spec a q ha0 ha
  have hfd := fd_K0 c.N0 2 (N - 1)
  have hfd2 : FiniteDimensional ℚ ℚ⟮(a ^ N)⁻¹⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hrep := F.rep (K0 N 2 (N - 1) ⊔ ℚ⟮(a ^ N)⁻¹⟯) (a ^ N)⁻¹ 1 inferInstance le_sup_left
    ((le_sup_right : ℚ⟮(a ^ N)⁻¹⟯ ≤ _) (mem_adjoin_simple_self ℚ _)) (one_mem _)
    (inv_ne_zero (pow_ne_zero _ ha0)) (by rw [one_pow]; exact fun h => ha (inv_eq_one.1 h.symm))
  have h1 : F.R (a ^ N)⁻¹ 1 1 = 1 := by
    have := hrep.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have h2 : red (F.R (a ^ N)⁻¹ 1) 1 = 1 := by
    show Matrix.GeneralLinearGroup.map _ (F.R (a ^ N)⁻¹ 1 1) = 1
    rw [h1, map_one]
  unfold ro
  rw [hX h 1 (gm0 c.pr hg) ⟨hs, fun x _ => hh x⟩, h2, mul_one, mul_inv_cancel, mul_one, inv_mul_cancel]
theorem ro_eq_one_of_Geo_of_Stb_zero (q : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) {h : GK} (hh : Geo h) (hs : StabilisesValuationRing₂ q.O h) : ro F X0 h = 1 := by
  obtain ⟨X, hX⟩ := F.spec0 q
  have hv : F.V0 1 1 = 1 := by
    have := F.v0mul 1 1 1 1 (one_mem _) (one_mem _) (one_pow _) (one_pow _)
    rw [mul_one (1 : G), map_one, mul_one] at this
    exact mul_eq_left.1 this.symm
  unfold ro
  rw [hX h 1 1 (gm0 c.pr (Geo_gm hh)) ⟨hs, fun x _ => hh.1 x⟩ (by rw [hh.2, constant_one₃, one_mul]), hv, reductionGL_one, mul_one,
    mul_inv_cancel, mul_one, inv_mul_cancel]

omit c in
theorem apply_eq_or_eq_neg_of_apply_sq {W : Kb} {g : GK} (h : g (W ^ 2) = W ^ 2) : g W = W ∨ g W = -W :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h])

theorem exists_W (kum : KummerCoversOfLine) : ∃ W : Kb, W ^ 2 = 1 - tt ^ N ∧ W ∈ p0.O ∧ p0.π W = 1 ∧
    (∀ g, IsOverCyclotomicGalois N g → g W = W → IsDiagonalGL (ro F X0 g)) ∧ (∀ g, IsOverCyclotomicGalois N g → g W = -W → IsAntidiagonalMatrix (ro F X0 g)) ∧
    ∃ γ, Geo γ ∧ γ W = -W := by
  have hN0 := c.N0
  have h2N : 0 < 2 * N := by omega
  obtain ⟨y, hy, hy0, hyO, hπ⟩ := exists_y p0 hN0
  have hm1 : (-1 : (kl p)ˣ) ≠ 1 := fun h => two_ne c.p2 (by
    have : (-1 : kl p) = 1 := by simpa using congrArg Units.val h
    linear_combination -this)
  let L : GK → (kl p)ˣ := fun g => if IsDiagonalGL (ro F X0 g) then 1 else -1
  have hL : IsOpenMultiplicativeFunction N L := by
    refine ⟨fun g h hg hh => ?_, ?_⟩
    · simp only [L, conjugatedRep_mul c hg hh]
      rcases c.mn g hg with h1 | h1 <;> rcases c.mn h hh with h2 | h2
      · simp [h1, h2, Dgl_mul h1 h2]
      · simp [h1, h2.nd, (da h1 h2).nd]
      · simp [h1.nd, h2, (ad h1 h2).nd]
      · simp [h1.nd, h2.nd, aa h1 h2]
    · obtain ⟨S, hS⟩ := exists_finset_fixing_imp_ro_eq_one c
      exact ⟨S, fun g hg hf => by simp [L, hS g hg hf, Dgl_one]⟩
  obtain ⟨b, hb⟩ := geo_char kum c.odd hL (iu j) (fun x y hx hy => rootReductionUnit_mul j h2N h2N hx hy)
    (fun ξ hξ c' hc => exists_eq_rootReductionUnit_pow j h2N c.hp hξ hc) (fun a q ha h hh hs => by
      have : ro F X0 h = 1 := by
        rcases eq_or_ne a 0 with rfl | ha0
        · exact ro_eq_one_of_Geo_of_Stb_zero c q hh hs
        · exact ro_eq_one_of_Stb_of_pow_ne_one c q ha0 ha (Geo_gm hh) hh.1 hs
      simp [L, this, Dgl_one]) hy hy0
  have hW : (y ^ N) ^ 2 = 1 - tt ^ N := by rw [← pow_mul', hy]
  have hW0 : y ^ N ≠ 0 := pow_ne_zero _ hy0
  have hne : ∀ g : GK, g (y ^ N) = y ^ N → g (y ^ N) ≠ -y ^ N := fun g h1 h2 =>
    hW0 (by rw [h1] at h2; exact self_eq_neg.1 h2)
  have hLN : ∀ g, L g ^ N = L g := fun g => by
    simp only [L]; split_ifs
    · exact one_pow _
    · exact c.odd.neg_one_pow
  have geo1 : ∀ h, Geo h → h (y ^ N) = y ^ N → IsDiagonalGL (ro F X0 h) := fun h hh e => by
    obtain ⟨h1, h2⟩ := kummerCocycle_spec₂ hN0 hy hy0 (Geo_gm (N := N) hh)
    have h3 : ky y h ^ N = 1 := constant_inj₂ (mul_right_cancel₀ hW0 (by
      rw [constant_pow₂, ← mul_pow, ← h2, ← map_pow, e, constant_one₃, one_mul]))
    have h4 : iu j (ky y h) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, coe_rootReductionUnit j hN0 h3, ← rootReduction_pow j hN0 h3, h3, rootReduction_one, Units.val_one])
    have h5 : L h = 1 := by rw [← hLN, hb h _ hh h2, pow_right_comm, h4, one_pow]
    by_contra hc
    simp only [L, if_neg hc] at h5
    exact hm1 h5
  have all1 : ∀ g, IsOverCyclotomicGalois N g → g (y ^ N) = y ^ N → IsDiagonalGL (ro F X0 g) := fun g hg e => by
    obtain ⟨σ, hσ, ho, z, hz, ht⟩ := id hg
    obtain ⟨g', ho', ht', hg', hπ', hX⟩ := dc0 c hσ hz
    have hgeo := geo_of ho' ho ht' ht
    have hg'y : g' y = y := by
      obtain ⟨h1, h2⟩ := kummerCocycle_spec₂ hN0 hy hy0 hg'
      have h3 := hπ' y hyO
      rw [h2, pi_mul p0 (constEmbed_mem_valuationRing p0 _) hyO, residue_constEmbed, hπ, mul_one, map_one] at h3
      rw [h2, h3, constant_one₃, one_mul]
    obtain ⟨e', he, hv⟩ := F.v0z
    rw [← mul_inv_cancel_left g' g, conjugatedRep_mul c hg' (Geo_gm hgeo), hX, V_split F hσ hz, reductionGL_mul]
    refine Dgl_mul (Dgl_mul (diagonal_reduction_zero_fibre c hσ) (Dgl_V1 F hN0 hv hz)) (geo1 _ hgeo ?_)
    show g'.symm (g _) = _
    rw [e, RingEquiv.symm_apply_eq, map_pow, hg'y]
  obtain ⟨γ, hγ, hγ0⟩ := c.ex
  have hA : IsAntidiagonalMatrix (ro F X0 γ) := (c.mn γ (Geo_gm hγ)).resolve_left fun h => Dgl_ne h 0 hγ0
  have hγW : γ (y ^ N) = -y ^ N :=
    (apply_eq_or_eq_neg_of_apply_sq (by rw [hW]; exact gm_fix (Geo_gm hγ))).resolve_left fun h => hA.nd (geo1 γ hγ h)
  refine ⟨y ^ N, hW, pow_mem hyO _, by rw [pi_pow p0 hyO, hπ, one_pow], all1, fun g hg e => ?_, γ, hγ, hγW⟩
  have h1 := all1 (γ * g) (Gm_mul (Geo_gm hγ) hg) (by
    show γ (g _) = _
    rw [e, map_neg, hγW, neg_neg])
  rw [conjugatedRep_mul c (Geo_gm hγ) hg] at h1
  exact (c.mn g hg).resolve_left fun h => (ad hA h).nd h1
end TotallyRealModularity.D.t
end
end
section
set_option linter.unusedSectionVars false
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity
noncomputable section
namespace TotallyRealModularity.D.t

def IsTranscendentalCoordinate (W : Kb) : Prop := Transcendental Qb W ∧ Algebra.IsAlgebraic Qb⟮W⟯ Kb
theorem IsTranscendentalCoordinate.ne {W : Kb} (h : IsTranscendentalCoordinate W) (a : Qb) : W ≠ kc a := fun e => h.1 (e ▸ isAlgebraic_algebraMap a)
theorem IsTranscendentalCoordinate.ne0 {W : Kb} (h : IsTranscendentalCoordinate W) : W ≠ 0 := fun e => h.1 (e ▸ isAlgebraic_zero)
theorem IsTranscendentalCoordinate.root {W y : Kb} (h : IsTranscendentalCoordinate W) {a : Qb} {M : ℕ} (hy : y ^ M = W - kc a) : IsTranscendentalCoordinate y := by
  have ht : W = y ^ M + algebraMap Qb Kb a := by rw [hy, constant_eq_algebraMap₂]; ring
  refine ⟨fun hal => h.1 (ht ▸ (hal.pow M).add (isAlgebraic_algebraMap a)), ?_⟩
  have : W ∈ Qb⟮y⟯ := by
    rw [ht]
    exact add_mem (pow_mem (mem_adjoin_simple_self Qb y) M) (_root_.algebraMap_mem _ _)
  have := h.2
  exact KummerLagrangeResolvent.alg_up ‹_›
theorem kc0 : kc 0 = 0 := by simp [constant_eq_algebraMap₂]
theorem constEmbedding_neg (a : Qb) : kc (-a) = -kc a := by simp [constant_eq_algebraMap₂]
theorem co_W {N : ℕ} (hN : 0 < N) {W : Kb} (hW : W ^ 2 = 1 - tt ^ N) : IsTranscendentalCoordinate W := by
  refine IsTranscendentalCoordinate.root (W := 1 - tt ^ N) ⟨fun h => transc ?_, DworkMonodromyPermutation.alg hN⟩ (a := 0) (M := 2) (by rw [kc0, sub_zero, hW])
  refine IsAlgebraic.of_pow hN ?_
  simpa using isAlgebraic_one.sub h
def IsGeometricFixingCoordinate (W : Kb) (g : GK) : Prop := Over g 1 ∧ g W = W
theorem over_mul₂ {g h : GK} {σ τ : G} (a : Over g σ) (b : Over h τ) : Over (g * h) (σ * τ) := fun x => by
  show g (h _) = _
  rw [b, a]; rfl
theorem over_inv₂ {g : GK} {σ : G} (a : Over g σ) : Over g⁻¹ σ⁻¹ := fun x => by
  show g.symm _ = _
  rw [RingEquiv.symm_apply_eq, a]
  show _ = kc (σ (σ⁻¹ x))
  simp
theorem mul_apply_eq_self_of_fixed {g h : GK} {W : Kb} (a : g W = W) (b : h W = W) : (g * h) W = W := by
  show g (h _) = _
  rw [b, a]
theorem inv_apply_eq_self_of_fixed₂ {g : GK} {W : Kb} (a : g W = W) : g⁻¹ W = W := by
  show g.symm _ = _
  rw [RingEquiv.symm_apply_eq, a]
theorem IsGeometricFixingCoordinate.mul {W g h} (a : IsGeometricFixingCoordinate W g) (b : IsGeometricFixingCoordinate W h) : IsGeometricFixingCoordinate W (g * h) := ⟨by simpa using over_mul₂ a.1 b.1, mul_apply_eq_self_of_fixed a.2 b.2⟩
theorem IsGeometricFixingCoordinate.inv {W g} (a : IsGeometricFixingCoordinate W g) : IsGeometricFixingCoordinate W g⁻¹ := ⟨by simpa using over_inv₂ a.1, inv_apply_eq_self_of_fixed₂ a.2⟩
theorem IsGeometricFixingCoordinate.one {W} : IsGeometricFixingCoordinate W 1 := ⟨fun _ => rfl, rfl⟩
theorem Over_conj_of_Over_one {g γ : GK} {σ : G} (hγ : Over γ 1) (hg : Over g σ) : Over (γ⁻¹ * g * γ) σ := by
  simpa using over_mul₂ (over_mul₂ (over_inv₂ hγ) hg) hγ
theorem conj_apply_eq_self_of_apply_eq_neg {g γ : GK} {W : Kb} (hγ : γ W = -W) (hg : g W = W) : (γ⁻¹ * g * γ) W = W := by
  show γ.symm (g (γ W)) = W
  rw [RingEquiv.symm_apply_eq, hγ, map_neg, hg]
theorem conj_apply_kummer_class {g γ : GK} {σ : G} {y : Kb} {d k : Qb} (hγ : Over γ 1) (hg : Over g σ) (hd : σ d = d)
    (h1 : γ y = kc d * y) (h2 : g y = kc k * y) : (γ⁻¹ * g * γ) y = kc k * y := by
  show γ.symm (g (γ y)) = _
  rw [RingEquiv.symm_apply_eq, h1, map_mul, map_mul, hg, hγ, hd, h1, h2]
  show _ = kc k * _
  ring
theorem root_neg {γ : GK} {W y : Kb} {M : ℕ} (hM : 0 < M) (h0 : W ≠ 0) (hy : y ^ M = W) (hγ : γ W = -W) :
    ∃ d : Qb, d ^ (2 * M) = 1 ∧ γ y = kc d * y :=
  ratio_const (f := W ^ 2) (by omega) (fun e => h0 (by rw [← hy, e, zero_pow hM.ne'])) (by rw [pow_mul', hy])
    (by rw [map_pow, hγ, neg_sq])

section kum
variable {A : Type} [CommGroup A] {W : Kb} {L : GK → A} (mul : ∀ g h, IsGeometricFixingCoordinate W g → IsGeometricFixingCoordinate W h → L (g * h) = L g * L h)
include mul
theorem L_one : L 1 = 1 := by
  have := mul 1 1 IsGeometricFixingCoordinate.one IsGeometricFixingCoordinate.one
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm
theorem L_eq {g h : GK} (hg : IsGeometricFixingCoordinate W g) (hh : IsGeometricFixingCoordinate W h) (e : L (g⁻¹ * h) = 1) : L h = L g := by
  rw [← mul_inv_cancel_left g h, mul _ _ hg (hg.inv.mul hh), e, mul_one]
theorem L_conj {g h : GK} (hg : IsGeometricFixingCoordinate W g) (hh : IsGeometricFixingCoordinate W h) : L (g⁻¹ * h * g) = L h := by
  have := mul g (g⁻¹ * h * g) hg ((hg.inv.mul hh).mul hg)
  rw [← mul_assoc, mul_inv_cancel_left, mul _ _ hh hg, mul_comm] at this
  exact (mul_left_cancel this).symm
theorem exists_kummer_root_trivializing_character (kum : KummerCoversOfLine) (hW : IsTranscendentalCoordinate W) (opn : ∃ S : Finset Kb, ∀ g, IsGeometricFixingCoordinate W g → (∀ y ∈ S, g y = y) → L g = 1)
    (hun : ∀ (a : Qb) (O : ValuationSubring Kb), a ≠ 0 → IsPlaceOver Qb Kb W a O → ∀ g, IsGeometricFixingCoordinate W g → StabilisesValuationRing₂ O g → L g = 1) :
    ∃ (M : ℕ) (y : Kb), 0 < M ∧ y ^ M = W ∧ ∀ g, IsGeometricFixingCoordinate W g → g y = y → L g = 1 := by
  obtain ⟨S, hS⟩ := opn
  have hG : ∀ g : Kb ≃ₐ[Qb] Kb, g W = W → IsGeometricFixingCoordinate W (rA g) := fun g hg => ⟨over_alg g, hg⟩
  let H : Subgroup (Kb ≃ₐ[Qb] Kb) :=
    { carrier := {g | g W = W ∧ L (rA g) = 1}
      one_mem' := ⟨rfl, L_one mul⟩
      mul_mem' := fun {a b} ha hb => ⟨((hG a ha.1).mul (hG b hb.1)).2, by
          have : rA (a * b) = rA a * rA b := rfl
          rw [this, mul _ _ (hG a ha.1) (hG b hb.1), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨(hG a ha.1).inv.2, by
          have : rA a⁻¹ = (rA a)⁻¹ := rfl
          have h2 := mul _ _ (hG a ha.1) (hG a ha.1).inv
          rw [mul_inv_cancel, L_one mul, ha.2, one_mul] at h2
          rw [this, ← h2]⟩ }
  obtain ⟨M, y, hM, hy, hfix⟩ := kum Qb Kb W H S {0} hW.1 hW.2 (fun g hg => hg.1) (fun g hg h hh => by
      have h1 := hG g hg
      have h2 := hG h hh
      have hc : rA (g * h * g⁻¹ * h⁻¹) = (rA g)⁻¹⁻¹ * rA h * (rA g)⁻¹ * (rA h)⁻¹ := rfl
      refine ⟨(((h1.mul h2).mul h1.inv).mul h2.inv).2, ?_⟩
      rw [hc, mul _ _ ((h1.inv.inv.mul h2).mul h1.inv) h2.inv, L_conj mul h1.inv h2, ← mul _ _ h2 h2.inv,
        mul_inv_cancel, L_one mul])
    (fun g hg hfix => ⟨hg, hS _ (hG g hg) hfix⟩)
    (fun a O ha hO g hg => ⟨hg.1, hun a O (by simpa using ha) hO _ (hG g hg.1) hg.2.1⟩)
  exact ⟨M, y 0, hM, by simpa using hy 0 (by simp), fun h hh hf =>
    (hfix (toAlg h hh.1) hh.2 (by simpa using hf)).2⟩
theorem L_swap (hW : IsTranscendentalCoordinate W) {M : ℕ} {y : Kb} (hM : 0 < M) (hy : y ^ M = W) (hf : ∀ g, IsGeometricFixingCoordinate W g → g y = y → L g = 1)
    {γ g : GK} (hγ : Over γ 1) (hγW : γ W = -W) (hg : IsGeometricFixingCoordinate W g) : L (γ⁻¹ * g * γ) = L g := by
  obtain ⟨d, -, hd⟩ := root_neg hM hW.ne0 hy hγW
  obtain ⟨k, -, hk⟩ := ratio_const hM (fun e => hW.ne0 (by rw [← hy, e, zero_pow hM.ne'])) hy hg.2
  have h1 : IsGeometricFixingCoordinate W (γ⁻¹ * g * γ) := ⟨Over_conj_of_Over_one hγ hg.1, conj_apply_eq_self_of_apply_eq_neg hγW hg.2⟩
  refine L_eq mul hg h1 (hf _ (hg.inv.mul h1) ?_)
  show g.symm ((γ⁻¹ * g * γ) y) = y
  rw [conj_apply_kummer_class hγ hg.1 rfl hd hk, RingEquiv.symm_apply_eq, hk]
theorem L_sq (hW : IsTranscendentalCoordinate W) {M : ℕ} {y : Kb} (hM : 0 < M) (hy : y ^ M = W) (hf : ∀ g, IsGeometricFixingCoordinate W g → g y = y → L g = 1)
    (hsq : ∀ g, IsGeometricFixingCoordinate W g → L g ^ 2 = 1) {ω : Kb} (hω : ω ^ 2 = W) {g : GK} (hg : IsGeometricFixingCoordinate W g) (e : g ω = ω) : L g = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq y two_pos
  have hr2 : r ^ (2 * M) = W := by rw [pow_mul, hr, hy]
  have hco : IsTranscendentalCoordinate r := hW.root (a := 0) (by rw [hr2, kc0, sub_zero])
  obtain ⟨ξ, -, hξ⟩ := ratio_const (by omega) hco.ne0 hr2 hg.2
  have h1 : g (r ^ M) = r ^ M := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (r ^ M) ^ 2 = ω ^ 2 by rw [← pow_mul', hr2, hω]) with h | h <;>
      simp [h, e]
  have h2 : ξ ^ M = 1 := constant_inj₂ (mul_right_cancel₀ (pow_ne_zero M hco.ne0) (by
    rw [constant_pow₂, ← mul_pow, ← hξ, ← map_pow, h1, constant_one₃, one_mul]))
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ξ two_pos
  have := hco.2
  obtain ⟨T, hT⟩ := KummerLagrangeResolvent.auto_ext hco.1 (ζ := η) (fun e => by simp [← hη, e, hM.ne'] at h2)
  have hT' : rA T r = kc η * r := hT
  have hP : IsGeometricFixingCoordinate W (rA T) := ⟨over_alg T, by
    rw [← hr2, map_pow, hT', mul_pow, ← constant_pow₂, pow_mul η, hη, h2, constant_one₃, one_mul]⟩
  have h3 := L_eq mul hg (hP.mul hP) (hf _ (hg.inv.mul (hP.mul hP)) (by
    rw [← hr, map_pow]
    congr 1
    show g.symm (rA T (rA T r)) = r
    rw [RingEquiv.symm_apply_eq, hT', map_mul, hP.1, hT', hξ, ← hη, constant_pow₂]
    show kc η * _ = _
    ring))
  rw [← h3, mul _ _ hP hP, ← sq, hsq _ hP]
end kum

section plc
variable {a : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ a)
theorem pi_add {x y : Kb} (hx : x ∈ q.O) (hy : y ∈ q.O) : q.π (x + y) = q.π x + q.π y :=
  q.rd.add _ _ (le_one q hx) (le_one q hy)
theorem pi_one : q.π 1 = 1 := q.rd.one
theorem pi_sub {x y : Kb} (hx : x ∈ q.O) (hy : y ∈ q.O) : q.π (x - y) = q.π x - q.π y := by
  have := pi_add q (sub_mem hx hy) hy
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
theorem val_of_pi {x : Kb} (hx : x ∈ q.O) (h : q.π x ≠ 0) : q.O.valuation x = 1 :=
  le_antisymm (le_one q hx) (not_lt.1 fun h2 => h ((q.rd.ker _ (le_one q hx)).2 h2))
theorem mem_of_pow {O : ValuationSubring Kb} {y : Kb} {m : ℕ} (hm : 0 < m) (h : y ^ m ∈ O) : y ∈ O := by
  rw [← ValuationSubring.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff_of_nonneg zero_le' hm.ne').1 h
theorem W_facts {N : ℕ} {W : Kb} (hW : W ^ 2 = 1 - tt ^ N) : W ∈ q.O ∧ q.π W ^ 2 = 1 - a ^ N := by
  have h1 : W ∈ q.O := mem_of_pow two_pos (by rw [hW]; exact sub_mem (one_mem _) (pow_mem (tt_mem q) _))
  exact ⟨h1, by rw [← pi_pow q h1, hW, pi_sub q (one_mem _) (pow_mem (tt_mem q) _), pi_pow q (tt_mem q), pi_tt, pi_one]⟩
theorem apply_root_eq_self_of_valuation_eq_one {h : GK} (hh : Over h 1) (hs : StabilisesValuationRing₂ q.O h) {y f : Kb} {m : ℕ}
    (hm : 0 < m) (hy : y ^ m = f) (hf : h f = f) (hv : q.O.valuation f = 1) : h y = y := by
  have hv := val_root _ hm hy hv
  have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨c, -, hc⟩ := ratio_const hm hy0 hy hf
  obtain ⟨ht, hal⟩ := root_facts (a := a) one_pos (pow_one (tt - algebraMap Qb Kb a))
  have hin := KummerLagrangeResolvent.inertia_of_stab (tt - algebraMap Qb Kb a) ht q.O (alg_mem q) (sub_nonunit q)
    (toAlg h hh) hs ((q.O.valuation_le_one_iff _).1 hv.le)
  rw [toAlg_apply, hc, ValuationSubring.mem_nonunits_iff] at hin
  have h1 : kc c * y - y = algebraMap Qb Kb (c - 1) * y := by
    rw [map_sub, map_one, sub_mul, one_mul]; rfl
  rw [h1, map_mul, hv, mul_one] at hin
  have h2 := KummerLagrangeResolvent.const_nonunit q.O (alg_mem q) ((ValuationSubring.mem_nonunits_iff _).2 hin)
  rw [hc, sub_eq_zero.1 h2, constant_one₃, one_mul]
end plc

theorem exists_place_of_isPlaceOver₂ {N : ℕ} (hN : 0 < N) {W : Kb} (hW : W ^ 2 = 1 - tt ^ N) {a : Qb} {O : ValuationSubring Kb}
    (h : IsPlaceOver Qb Kb W a O) : ∃ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0), q.O = O ∧ q.π W = a := by
  have hco : IsTranscendentalCoordinate (W - kc a) := (co_W hN hW).root (M := 1) (pow_one _)
  have ht : tt ∈ O := mem_of_pow hN (by
    rw [show tt ^ N = 1 - W ^ 2 by rw [hW]; ring]; exact sub_mem (one_mem _) (pow_mem h.2.1 _))
  have := hco.2
  obtain ⟨t0, h0⟩ := KummerLagrangeResolvent.residue_k _ hco.1 O h.1 ((ValuationSubring.mem_nonunits_iff _).2 h.2.2) ht
  obtain ⟨q, rfl⟩ := exists_place_of_isPlaceOver₃ ⟨h.1, ht, (ValuationSubring.mem_nonunits_iff _).1 h0⟩
  refine ⟨t0, q, rfl, ?_⟩
  have h1 := (q.rd.ker _ (le_one q (sub_mem h.2.1 (constEmbed_mem_valuationRing q a)))).2 h.2.2
  rwa [pi_sub q h.2.1 (constEmbed_mem_valuationRing q a), residue_constEmbed, sub_eq_zero] at h1
theorem places_over_one_conjugate {W : Kb} (hW : IsTranscendentalCoordinate W) {O O' : ValuationSubring Kb} (h : IsPlaceOver Qb Kb W 1 O) (h' : IsPlaceOver Qb Kb W 1 O') :
    ∃ T : GK, IsGeometricFixingCoordinate W T ∧ ∀ g, StabilisesValuationRing₂ O' g → StabilisesValuationRing₂ O (T⁻¹ * g * T) := by
  have hco : IsTranscendentalCoordinate (W - kc 1) := hW.root (M := 1) (pow_one _)
  have := hco.2
  obtain ⟨T, hT⟩ := KummerLagrangeResolvent.conj_k _ hco.1 O O' h.1 h'.1 ((ValuationSubring.mem_nonunits_iff _).2 h.2.2)
    ((ValuationSubring.mem_nonunits_iff _).2 h'.2.2)
  have h1 : Over T.toRingEquiv 1 := fun x => T.commutes (algebraMap Qb Qb⟮W - kc 1⟯ x)
  refine ⟨T.toRingEquiv, ⟨h1, ?_⟩, fun g hg z => ?_⟩
  · have h2 : T.toRingEquiv (W - kc 1) = W - kc 1 := T.commutes (AdjoinSimple.gen Qb (W - kc 1))
    rw [map_sub, h1] at h2
    simpa using h2
  · show T.symm (g (T z)) ∈ O ↔ _
    rw [hT, T.apply_symm_apply, hg, ← hT]
end TotallyRealModularity.D.t
end
end
section
set_option linter.unusedSectionVars false
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity
noncomputable section
namespace TotallyRealModularity.D.t

theorem kys {g : GK} {y f : Kb} {m : ℕ} (hm : 0 < m) (h0 : y ≠ 0) (hy : y ^ m = f) (hf : g f = f) :
    ky y g ^ m = 1 ∧ g y = kc (ky y g) * y := by
  obtain ⟨c, hc, hgc⟩ := ratio_const hm h0 hy hf
  rw [kummerCocycle_eq h0 hgc]
  exact ⟨hc, hgc⟩
theorem kummerCharacter_mul₂ {g h : GK} {σ : G} {y : Kb} {a b : Qb} (h0 : y ≠ 0) (ho : Over g σ) (hb : σ b = b)
    (h1 : g y = kc a * y) (h2 : h y = kc b * y) : ky y (g * h) = a * b := by
  refine kummerCocycle_eq h0 ?_
  show g (h y) = _
  rw [h2, map_mul, ho, h1, hb, constant_mul₃]
  ring
theorem ky_eq_one_of_fixed {g : GK} {y : Kb} (h0 : y ≠ 0) (h : g y = y) : ky y g = 1 := kummerCocycle_eq h0 (by rw [constant_one₃, one_mul, h])
def FixesOverCyclotomicField (N : ℕ) (W : Kb) (g : GK) : Prop := ∃ σ ∈ Gal (cyc (4 * N)), Over g σ ∧ g W = W
theorem IsGeometricFixingCoordinate.hw {N W g} (h : IsGeometricFixingCoordinate W g) : FixesOverCyclotomicField N W g := ⟨1, one_mem _, h.1, h.2⟩
theorem FixesOverCyclotomicField.mul {N W g h} (a : FixesOverCyclotomicField N W g) (b : FixesOverCyclotomicField N W h) : FixesOverCyclotomicField N W (g * h) := by
  obtain ⟨σ, a1, a2, a3⟩ := a
  obtain ⟨τ, b1, b2, b3⟩ := b
  exact ⟨_, mul_mem a1 b1, over_mul₂ a2 b2, mul_apply_eq_self_of_fixed a3 b3⟩
theorem FixesOverCyclotomicField.cj {N W g γ} (a : FixesOverCyclotomicField N W g) (hγ : Over γ 1) (h : γ W = -W) : FixesOverCyclotomicField N W (γ⁻¹ * g * γ) := by
  obtain ⟨σ, a1, a2, a3⟩ := a
  exact ⟨σ, a1, Over_conj_of_Over_one hγ a2, conj_apply_eq_self_of_apply_eq_neg h a3⟩
theorem tt0 : tt ≠ 0 := fun e => transc (e ▸ isAlgebraic_zero)
theorem FixesOverCyclotomicField.gm {N W g} (hN : 0 < N) (hW : W ^ 2 = 1 - tt ^ N) (a : FixesOverCyclotomicField N W g) : IsOverCyclotomicGalois N g := by
  obtain ⟨σ, a1, a2, a3⟩ := a
  obtain ⟨z, h1, h2⟩ := ratio_const (h := g) hN tt0 rfl (by
    rw [show tt ^ N = 1 - W ^ 2 by rw [hW]; ring, map_sub, map_one, map_pow, a3])
  exact ⟨σ, Gal_mul_r _ _ a1, a2, z, h1, h2⟩

variable {N p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}
theorem iu_one_eq_one (j : Qb →+* Ql p) : iu j 1 = 1 := Units.ext (by rw [coe_rootReductionUnit j one_pos (one_pow _), rootReduction_one, Units.val_one])
theorem iu_inv_of_pow_eq_one {x : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : iu j x⁻¹ = (iu j x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rootReductionUnit_mul j hm hm (by rw [inv_pow, hx, inv_one]) hx, inv_mul_cancel₀ (fun e => by simp [e, hm.ne'] at hx), iu_one_eq_one]
theorem iu_pow_eq_one_of_pow_eq_one {x : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : iu j x ^ m = 1 := Units.ext (by
  rw [Units.val_pow_eq_pow_val, coe_rootReductionUnit j hm hx, ← rootReduction_pow j hm hx, hx, rootReduction_one, Units.val_one])

variable (F : RankTwoDworkFamily N p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin 2) (kl p))
structure PolarizationCharacterData (W : Kb) (γ : GK) (v : Kb) (e : ZMod N) : Prop extends Cx F p0 X0 where
  hW : W ^ 2 = 1 - tt ^ N
  pi : p0.π W = 1
  dg : ∀ g, IsOverCyclotomicGalois N g → g W = W → IsDiagonalGL (ro F X0 g)
  ad : ∀ g, IsOverCyclotomicGalois N g → g W = -W → IsAntidiagonalMatrix (ro F X0 g)
  geo : Geo γ
  neg : γ W = -W
  hv : v ^ N = 1 + W
  v0 : ∀ z : Qb, z ^ N = 1 → (gn (F.V0 1 z)).val =
    Matrix.diagonal fun i : Fin 2 => j z ^ (e * ((N - 1 : ℕ) : ZMod N) ^ i.val).val
def L0 (v : Kb) (e : ZMod N) (g : GK) : (kl p)ˣ := diagonalEntryUnit (ro F X0 g) 0 * (iu j (ky (tt / v ^ 2) g) ^ e.val)⁻¹
def L1 (v : Kb) (e : ZMod N) (g : GK) : (kl p)ˣ := diagonalEntryUnit (ro F X0 g) 1 * iu j (ky (tt / v ^ 2) g) ^ e.val
variable {F p0 X0} {W : Kb} {γ : GK} {v : Kb} {e : ZMod N} (c : PolarizationCharacterData F p0 X0 W γ v e)
include c
theorem PolarizationCharacterData.co : IsTranscendentalCoordinate W := co_W c.N0 c.hW
theorem PolarizationCharacterData.p1 : 1 + W ≠ 0 := fun h => c.co.ne (-1) (by rw [constEmbedding_neg, constant_one₃]; linear_combination h)
theorem PolarizationCharacterData.m1 : 1 - W ≠ 0 := fun h => c.co.ne 1 (by rw [constant_one₃]; linear_combination -h)
theorem PolarizationCharacterData.vn : v ≠ 0 := fun h => c.p1 (by rw [← c.hv, h, zero_pow c.N0.ne'])
theorem PolarizationCharacterData.un : tt / v ^ 2 ≠ 0 := div_ne_zero tt0 (pow_ne_zero _ c.vn)
theorem PolarizationCharacterData.hu : (tt / v ^ 2) ^ N = (1 - W) / (1 + W) := by
  have := c.p1
  rw [div_pow, pow_right_comm, c.hv, show tt ^ N = 1 - W ^ 2 by rw [c.hW]; ring]
  field_simp
  ring
theorem PolarizationCharacterData.ku {g : GK} (h : g W = W) : ky (tt / v ^ 2) g ^ N = 1 ∧ g (tt / v ^ 2) = kc (ky (tt / v ^ 2) g) * (tt / v ^ 2) :=
  kys c.N0 c.un c.hu (by rw [map_div₀, map_sub, map_add, map_one, h])
theorem PolarizationCharacterData.gm {g : GK} (h : FixesOverCyclotomicField N W g) : IsOverCyclotomicGalois N g := h.gm c.N0 c.hW
theorem PolarizationCharacterData.dg' {g : GK} (h : FixesOverCyclotomicField N W g) : IsDiagonalGL (ro F X0 g) := c.dg g (c.gm h) h.choose_spec.2.2
theorem L0_mul {g h : GK} (a : FixesOverCyclotomicField N W g) (b : FixesOverCyclotomicField N W h) : L0 F X0 v e (g * h) = L0 F X0 v e g * L0 F X0 v e h := by
  obtain ⟨σ, a1, a2, a3⟩ := id a
  have h1 := c.ku a3
  have h2 := c.ku b.choose_spec.2.2
  unfold L0
  rw [conjugatedRep_mul c.toCx (c.gm a) (c.gm b), diagonalEntryUnit_mul (c.dg' a) (c.dg' b),
    kummerCharacter_mul₂ c.un a2 (fix_root (Gal_mul_r _ _ a1) h2.1) h1.2 h2.2, rootReductionUnit_mul j c.N0 c.N0 h1.1 h2.1, mul_pow, mul_inv]
  exact mul_mul_mul_comm _ _ _ _
theorem L0_conj_eq_L1 {g : GK} (a : FixesOverCyclotomicField N W g) : L0 F X0 v e (γ⁻¹ * g * γ) = L1 F X0 v e g := by
  obtain ⟨σ, a1, a2, a3⟩ := id a
  have a' := a.cj c.geo.1 c.neg
  have gγ : IsOverCyclotomicGalois N γ := Geo_gm c.geo
  have h1 := swap (c.ad γ gγ c.neg) (c.dg' a) (c.dg' a') (by
    rw [← conjugatedRep_mul c.toCx gγ (c.gm a'), ← conjugatedRep_mul c.toCx (c.gm a) gγ, ← mul_assoc, mul_inv_cancel_left])
  obtain ⟨k1, k2⟩ := c.ku a3
  obtain ⟨u, hu⟩ : ∃ u, u = tt / v ^ 2 := ⟨_, rfl⟩
  have u0 := c.un
  have uN := c.hu
  unfold L0 L1
  rw [← hu] at k1 k2 u0 uN ⊢
  obtain ⟨d, hd⟩ := KummerLagrangeResolvent.root_in_k (k := Qb) c.N0 (x := γ u * u) (by
    have := c.p1
    have := c.m1
    rw [mul_pow, ← map_pow, uN, map_div₀, map_sub, map_add, map_one, c.neg, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp)
  have hdN : d ^ N = 1 := constant_inj₂ (by
    have := c.p1
    have := c.m1
    rw [constant_pow₂, constant_one₃, constant_eq_algebraMap₂, hd, mul_pow, ← map_pow, uN, map_div₀, map_sub, map_add, map_one, c.neg,
      sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp)
  have k0 : kc (ky u g) ≠ 0 := fun e => by
    rw [e, zero_mul, map_eq_zero_iff _ g.injective] at k2
    exact u0 k2
  have h2 : ky u (γ⁻¹ * g * γ) = (ky u g)⁻¹ := kummerCocycle_eq u0 (by
    have h3 : γ u = kc d / u := by rw [constant_eq_algebraMap₂, hd]; field_simp
    show γ.symm (g (γ u)) = _
    rw [RingEquiv.symm_apply_eq, map_mul, c.geo.1, h3, map_div₀, a2, fix_root (Gal_mul_r _ _ a1) hdN]
    generalize ky u g = k at k0 k2 ⊢
    rw [k2]
    show _ = kc k⁻¹ * _
    rw [constant_eq_algebraMap₂ k⁻¹, map_inv₀, ← constant_eq_algebraMap₂]
    field_simp)
  rw [h1, h2, iu_inv_of_pow_eq_one c.N0 k1, inv_pow, inv_inv]
theorem L1_mul {g h : GK} (a : FixesOverCyclotomicField N W g) (b : FixesOverCyclotomicField N W h) : L1 F X0 v e (g * h) = L1 F X0 v e g * L1 F X0 v e h := by
  rw [← L0_conj_eq_L1 c a, ← L0_conj_eq_L1 c b, ← L0_conj_eq_L1 c (a.mul b), ← L0_mul c (a.cj c.geo.1 c.neg) (b.cj c.geo.1 c.neg)]
  congr 1
  group
theorem PolarizationCharacterData.one_add_mem_and_residue_eq_two : (1 + W) ∈ p0.O ∧ p0.π (1 + W) = 2 := by
  have h := (W_facts p0 c.hW).1
  exact ⟨add_mem (one_mem _) h, by rw [pi_add p0 (one_mem _) h, pi_one, c.pi]; norm_num⟩
theorem at_p0 {g : GK} (hg : IsGeometricFixingCoordinate W g) (hs : StabilisesValuationRing₂ p0.O g) : L0 F X0 v e g = 1 ∧ L1 F X0 v e g = 1 := by
  have hN := c.N0
  have : NeZero N := ⟨hN.ne'⟩
  have gm := c.gm hg.hw
  obtain ⟨-, -, -, z, hz, ht⟩ := id gm
  have h1 : g v = v := apply_root_eq_self_of_valuation_eq_one p0 hg.1 hs hN c.hv (by rw [map_add, map_one, hg.2])
    (val_of_pi p0 c.one_add_mem_and_residue_eq_two.1 (by rw [c.one_add_mem_and_residue_eq_two.2]; norm_num))
  have h2 : ky (tt / v ^ 2) g = z := kummerCocycle_eq c.un (by rw [map_div₀, map_pow, h1, ht, mul_div_assoc])
  have h3 : ∀ i, (diagonalEntryUnit (ro F X0 g) i : kl p) = io j z ^ (e * ((N - 1 : ℕ) : ZMod N) ^ i.val).val := fun i => by
    rw [coe_diagonalEntryUnit (c.dg' hg.hw), ro_eq_rd_V0_of_Stb c.toCx gm hg.1 hs ht, reduced_root_of_unity_action_eq_diagonal F hN c.v0 hz, Matrix.diagonal_apply_eq]
  unfold L0 L1
  rw [h2, mul_inv_eq_one, mul_eq_one_iff_eq_inv, ← inv_pow, ← iu_inv_of_pow_eq_one hN hz]
  refine ⟨Units.ext ?_, Units.ext ?_⟩
  · rw [h3, Units.val_pow_eq_pow_val, coe_rootReductionUnit j hN hz]; simp
  · rw [h3, coe_rootReductionUnit_inv_pow j hN hz, cast_u hN]; simp
theorem at_one {O : ValuationSubring Kb} (hO : IsPlaceOver Qb Kb W 1 O) {g : GK} (hg : IsGeometricFixingCoordinate W g) (hs : StabilisesValuationRing₂ O g) :
    L0 F X0 v e g = 1 ∧ L1 F X0 v e g = 1 := by
  have h := (W_facts p0 c.hW).1
  obtain ⟨T, hT, hT2⟩ := places_over_one_conjugate c.co (O := p0.O) ⟨alg_mem p0, h, (p0.rd.ker _ (le_one p0 (sub_mem h (alg_mem p0 _)))).1 (by
    rw [pi_sub p0 h (alg_mem p0 _), ← constant_eq_algebraMap₂, residue_constEmbed, c.pi, sub_self])⟩ hO
  have h1 := at_p0 c ((hT.inv.mul hg).mul hT) (hT2 g hs)
  rwa [L_conj (fun g h a b => L0_mul c a.hw b.hw) hT hg, L_conj (fun g h a b => L1_mul c a.hw b.hw) hT hg] at h1
theorem L0_eq_one_of_stabilizes (a : Qb) (O : ValuationSubring Kb) (ha : a ≠ 0) (hO : IsPlaceOver Qb Kb W a O) (g : GK) (hg : IsGeometricFixingCoordinate W g)
    (hs : StabilisesValuationRing₂ O g) : L0 F X0 v e g = 1 := by
  rcases eq_or_ne a 1 with rfl | h1
  · exact (at_one c hO hg hs).1
  rcases eq_or_ne a (-1) with rfl | h2
  · let O' : ValuationSubring Kb := O.comap ((γ⁻¹ : Kb ≃+* Kb) : Kb →+* Kb)
    have hm : ∀ z, z ∈ O' ↔ γ⁻¹ z ∈ O := fun z => ValuationSubring.mem_comap
    have hi : γ⁻¹ W = -W := by
      show γ.symm _ = _
      rw [RingEquiv.symm_apply_eq, map_neg, c.neg, neg_neg]
    have hg' : IsGeometricFixingCoordinate W (γ⁻¹⁻¹ * g * γ⁻¹) := ⟨Over_conj_of_Over_one (Geo_inv c.geo).1 hg.1, conj_apply_eq_self_of_apply_eq_neg hi hg.2⟩
    have h3 := (at_one c (O := O') ⟨fun x => by rw [hm, ← constant_eq_algebraMap₂, (Geo_inv c.geo).1]; exact hO.1 _,
      by rw [hm, hi]; exact neg_mem hO.2.1, by
        rw [← ValuationSubring.mem_nonunits_iff]
        refine O'.mem_nonunits_iff_or.2 (Or.inr ?_)
        have h4 := (O.mem_nonunits_iff_or.1 ((ValuationSubring.mem_nonunits_iff _).2 hO.2.2)).resolve_left
          (sub_ne_zero.2 (c.co.ne (-1)))
        rw [hm, map_inv₀, map_sub, hi, map_one, map_one, show -W - 1 = -(W - algebraMap Qb Kb (-1)) by simp; ring,
          inv_neg, neg_mem_iff]
        exact h4⟩ hg' fun z => by
      rw [hm, hm]
      show γ.symm (γ (g (γ⁻¹ z))) ∈ O ↔ _
      rw [RingEquiv.symm_apply_apply, hs]).2
    rw [← L0_conj_eq_L1 c hg'.hw] at h3
    simpa [mul_assoc] using h3
  obtain ⟨t0, q, rfl, hq⟩ := exists_place_of_isPlaceOver₂ c.N0 c.hW hO
  obtain ⟨h3, h4⟩ := W_facts q c.hW
  rw [hq] at h4
  have h5 := ro_eq_one_of_Stb_of_pow_ne_one c.toCx q (fun e => by
    rw [e, zero_pow c.N0.ne', sub_zero] at h4
    exact (mul_self_eq_one_iff.1 (by rw [← sq, h4])).elim h1 h2) (fun e => ha (by simpa [e] using h4)) (c.gm hg.hw) hg.1 hs
  have h6 := apply_root_eq_self_of_valuation_eq_one q hg.1 hs c.N0 c.hu (by rw [map_div₀, map_sub, map_add, map_one, hg.2]) (by
    rw [map_div₀, val_of_pi q (sub_mem (one_mem _) h3) (by
      rw [pi_sub q (one_mem _) h3, pi_one, hq]; exact sub_ne_zero.2 h1.symm), val_of_pi q (add_mem (one_mem _) h3) (by
      rw [pi_add q (one_mem _) h3, pi_one, hq]; exact fun e => h2 (by linear_combination e)), div_one])
  unfold L0
  rw [h5, diagUnit_one, ky_eq_one_of_fixed c.un h6, iu_one_eq_one]
  simp
theorem trace_rhob_eq_add_of_diagonal {g : GK} (hd : IsDiagonalGL (ro F X0 g)) :
    (F.rhob g).val.trace = (diagonalEntryUnit (ro F X0 g) 0 : kl p) + diagonalEntryUnit (ro F X0 g) 1 := by
  rw [coe_diagonalEntryUnit hd, coe_diagonalEntryUnit hd, ← Matrix.trace_fin_two]
  exact (Matrix.trace_units_conj' X0 _).symm
theorem det_sq (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) {g : GK} {σ : G} (hg : FixesOverCyclotomicField N W g) (ho : Over g σ) (h : L0 F X0 v e g = L1 F X0 v e g) :
    (L0 F X0 v e g : kl p) ^ 2 * om p σ ^ (N - 2) = 1 := by
  have hd := c.dg' hg
  have hK : (iu j (ky (tt / v ^ 2) g) ^ e.val) ^ N = 1 := by
    rw [pow_right_comm, iu_pow_eq_one_of_pow_eq_one c.N0 (c.ku hg.choose_spec.2.2).1, one_pow]
  have h0 : diagonalEntryUnit (ro F X0 g) 0 = L0 F X0 v e g * iu j (ky (tt / v ^ 2) g) ^ e.val := by simp [L0]
  have h1 : diagonalEntryUnit (ro F X0 g) 1 = L0 F X0 v e g * (iu j (ky (tt / v ^ 2) g) ^ e.val)⁻¹ := by rw [h]; simp [L1]
  generalize iu j (ky (tt / v ^ 2) g) ^ e.val = K at *
  have h2 := det_eq hi F c.pr c.p2 (gm0 c.pr (c.gm hg)) ho (by
    rw [trace_rhob_eq_add_of_diagonal c hd, h0, h1, Units.val_mul, Units.val_mul, ← mul_add]
    refine mul_ne_zero (Units.ne_zero _) fun e => two_ne c.p2 ?_
    have h3 : (K : kl p) ^ 2 = -1 := by linear_combination (K : kl p) * e - K.mul_inv
    have h4 : ((K : kl p) ^ 2) ^ N = 1 := by rw [pow_right_comm, ← Units.val_pow_eq_pow_val, hK]; simp
    rw [h3, c.odd.neg_one_pow] at h4
    linear_combination -h4)
  have h3 : (F.rhob g).val.det = (ro F X0 g).val.det := (Matrix.det_units_conj' X0 _).symm
  rw [h3, Matrix.det_fin_two, hd 0 1 (by decide), zero_mul, sub_zero, ← coe_diagonalEntryUnit hd, ← coe_diagonalEntryUnit hd, h0, h1,
    ← Units.val_mul, mul_mul_mul_comm, mul_inv_cancel, mul_one, Units.val_mul, ← sq] at h2
  exact h2
theorem geo_form (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (kum : KummerCoversOfLine) {ω : Kb} (hω : ω ^ 2 = W) :
    ∃ b : ℕ, ∀ g, IsGeometricFixingCoordinate W g → L0 F X0 v e g = iu j (ky ω g) ^ b := by
  have mul : ∀ g h, IsGeometricFixingCoordinate W g → IsGeometricFixingCoordinate W h → _ := fun g h a b => L0_mul c a.hw b.hw
  obtain ⟨M, y, hM, hy, hf⟩ := exists_kummer_root_trivializing_character mul kum c.co (by
    obtain ⟨S, hS⟩ := exists_finset_fixing_imp_ro_eq_one c.toCx
    refine ⟨insert (tt / v ^ 2) S, fun g hg hf => ?_⟩
    unfold L0
    rw [hS g (c.gm hg.hw) fun z hz => hf z (Finset.mem_insert_of_mem hz), diagUnit_one,
      ky_eq_one_of_fixed c.un (hf _ (Finset.mem_insert_self _ _)), iu_one_eq_one]
    simp) (L0_eq_one_of_stabilizes c)
  have hsq : ∀ g, IsGeometricFixingCoordinate W g → L0 F X0 v e g ^ 2 = 1 := fun g hg => Units.ext (by
    have := det_sq c hi hg.hw hg.1 (by rw [← L0_conj_eq_L1 c hg.hw, L_swap mul c.co hM hy hf c.geo.1 c.neg hg])
    rw [← TwistedCountIntegrality.coe_modCyclotomicCharacterUnit, map_one] at this
    simpa using this)
  have hco : IsTranscendentalCoordinate ω := c.co.root (a := 0) (by rw [hω, kc0, sub_zero])
  have := hco.2
  obtain ⟨T, hT⟩ := KummerLagrangeResolvent.auto_ext hco.1 (ζ := (-1 : Qb)) (by norm_num)
  have hT' : rA T ω = -ω := by simpa using hT
  have hP : IsGeometricFixingCoordinate W (rA T) := ⟨over_alg T, by rw [← hω, map_pow, hT', neg_sq]⟩
  obtain ⟨b, hb⟩ := exists_eq_rootReductionUnit_pow j two_pos (fun h => c.hp (h.mul_right N)) (IsPrimitiveRoot.neg_one 0 (by norm_num)) (hsq _ hP)
  refine ⟨b, fun g hg => ?_⟩
  rcases apply_eq_or_eq_neg_of_apply_sq (W := ω) (g := g) (by rw [hω, hg.2]) with h | h
  · rw [L_sq mul c.co hM hy hf hsq hω hg h, ky_eq_one_of_fixed hco.ne0 h, iu_one_eq_one, one_pow]
  · rw [kummerCocycle_eq hco.ne0 (c := -1) (by rw [h, constEmbedding_neg, constant_one₃]; ring), ← hb]
    refine L_eq mul hP hg (L_sq mul c.co hM hy hf hsq hω (hP.inv.mul hg) ?_)
    show (rA T).symm (g ω) = ω
    rw [RingEquiv.symm_apply_eq, h, hT']
end TotallyRealModularity.D.t
end
end
section
set_option linter.unusedSectionVars false
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity
noncomputable section
namespace TotallyRealModularity.D.t

variable {N p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} {F : RankTwoDworkFamily N p j J}
  {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin 2) (kl p)}
theorem fix_pi {a : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ a) {g : GK} {σ : G} (hπ : ∀ x ∈ q.O, q.π (g x) = σ (q.π x)) {y : Kb} {k : Qb}
    (hy : y ∈ q.O) (h : g y = kc k * y) : σ (q.π y) = k * q.π y := by
  rw [← hπ y hy, h, pi_mul q (constEmbed_mem_valuationRing q _) hy, residue_constEmbed]
theorem fix_pi1 {a : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ a) {g : GK} {σ : G} (hπ : ∀ x ∈ q.O, q.π (g x) = σ (q.π x)) {y f : Kb} {m : ℕ}
    (hm : 0 < m) (hy : y ^ m = f) (hf : g f = f) (hO : f ∈ q.O) (h0 : q.π f ≠ 0) (hσ : σ (q.π y) = q.π y) : g y = y := by
  have hyO : y ∈ q.O := mem_of_pow hm (hy ▸ hO)
  have h1 : q.π y ≠ 0 := fun e => h0 (by rw [← hy, pi_pow q hyO, e, zero_pow hm.ne'])
  have h2 : y ≠ 0 := fun e => by simpa [e] using val_of_pi q hyO h1
  obtain ⟨k, -, hk⟩ := ratio_const hm h2 hy hf
  have h3 := fix_pi q hπ hyO hk
  rw [hσ] at h3
  rw [hk, (mul_left_eq_self₀.1 h3.symm).resolve_right h1, constant_one₃, one_mul]

theorem form (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (kum : KummerCoversOfLine) (c0 : Cx F p0 X0) :
    ∃ (W u ω : Kb) (θ : G → (kl p)ˣ) (e : ZMod N) (b : ℕ), W ^ 2 = 1 - tt ^ N ∧ u ^ N = (1 - W) / (1 + W) ∧ ω ^ 2 = W ∧
      IsUnit e ∧ IsHom (Gal (cyc (4 * N))) θ ∧ Sm (Gal (cyc (4 * N))) θ ∧
      (∀ g ∈ Gal (cyc (4 * N)), ((θ g : (kl p)ˣ) : kl p) ^ 2 * om p g ^ (N - 2) = 1) ∧
      (∀ g, IsOverCyclotomicGalois N g → g W = -W → (F.rhob g).val.trace = 0) ∧
      ∀ g σ, σ ∈ Gal (cyc (4 * N)) → Over g σ → g W = W → ∃ k κ : Qb, k ^ N = 1 ∧ κ ^ 2 = 1 ∧ g u = kc k * u ∧
        g ω = kc κ * ω ∧ (F.rhob g).val.trace =
          θ σ * io j k ^ e.val * io j κ ^ b + θ σ * io j k⁻¹ ^ e.val * io j κ ^ b := by
  have hN := c0.N0
  obtain ⟨W, hW, hO, hπ, dg, ad, γ, geo, neg⟩ := exists_W c0 kum
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (1 + W) hN
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq W two_pos
  obtain ⟨e, he, v0⟩ := F.v0z
  have c : PolarizationCharacterData F p0 X0 W γ v e := ⟨c0, hW, hπ, dg, ad, geo, neg, hv, v0⟩
  obtain ⟨b, hb⟩ := geo_form c hi kum hω
  have ω0 : ω ≠ 0 := fun h => c.co.ne0 (by rw [← hω, h]; simp)
  have kω : ∀ g : GK, g W = W → _ := fun g h => kys (g := g) two_pos ω0 hω h
  have fx2 : ∀ (σ : G) (x : Qb), x ^ 2 = 1 → σ x = x := fun σ x h => by
    rcases mul_self_eq_one_iff.1 ((sq x).symm.trans h) with h | h <;> simp [h]
  let L : GK → (kl p)ˣ := fun g => L0 F X0 v e g * (iu j (ky ω g) ^ b)⁻¹
  have mul : ∀ g h, FixesOverCyclotomicField N W g → FixesOverCyclotomicField N W h → L (g * h) = L g * L h := fun g h a a' => by
    obtain ⟨σ, -, a2, a3⟩ := id a
    have h1 := kω g a3
    have h2 := kω h a'.choose_spec.2.2
    simp only [L]
    rw [L0_mul c a a', kummerCharacter_mul₂ ω0 a2 (fx2 _ _ h2.1) h1.2 h2.2, rootReductionUnit_mul j two_pos two_pos h1.1 h2.1, mul_pow, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have same : ∀ g h σ, σ ∈ Gal (cyc (4 * N)) → Over g σ → Over h σ → g W = W → h W = W → L h = L g :=
    fun g h σ a1 a2 a3 a4 a5 => by
      have hP : IsGeometricFixingCoordinate W (g⁻¹ * h) := ⟨by simpa using over_mul₂ (over_inv₂ a2) a3, mul_apply_eq_self_of_fixed (inv_apply_eq_self_of_fixed₂ a4) a5⟩
      rw [← mul_inv_cancel_left g h, mul _ _ ⟨σ, a1, a2, a4⟩ hP.hw]
      simp [L, hb _ hP]
  choose sec s1 s2 s3 s4 using fun σ : G => exists_decomposition_elt_scaling p0 σ 1 one_ne_zero (by simp)
  have sg : ∀ σ ∈ Gal (cyc (4 * N)), IsOverCyclotomicGalois N (sec σ) := fun σ h => ⟨σ, Gal_mul_r _ _ h, s1 σ, 1, one_pow _, s2 σ⟩
  have sW : ∀ σ ∈ Gal (cyc (4 * N)), sec σ W = W := fun σ h =>
    fix_pi1 p0 (s4 σ) two_pos hW (gm_fix (sg σ h)) (hW ▸ pow_mem hO 2) (by rw [← hW, pi_pow p0 hO, hπ]; simp)
      (by rw [hπ, map_one])
  have sH : ∀ σ ∈ Gal (cyc (4 * N)), FixesOverCyclotomicField N W (sec σ) := fun σ h => ⟨σ, h, s1 σ, sW σ h⟩
  have key : ∀ g σ, σ ∈ Gal (cyc (4 * N)) → Over g σ → g W = W →
      L0 F X0 v e g = L (sec σ) * iu j (ky ω g) ^ b ∧ L1 F X0 v e g = L (sec σ) * iu j (ky ω g) ^ b := by
    intro g σ a1 a2 a3
    obtain ⟨d, hd, hd2⟩ := root_neg two_pos c.co.ne0 hω neg
    have h1 := same _ _ σ a1 (s1 σ) a2 (sW σ a1) a3
    have h2 := same _ _ σ a1 (s1 σ) (Over_conj_of_Over_one geo.1 a2) (sW σ a1) (conj_apply_eq_self_of_apply_eq_neg neg a3)
    refine ⟨by rw [← h1]; simp [L], ?_⟩
    rw [← h2]
    simp only [L]
    rw [L0_conj_eq_L1 c ⟨σ, a1, a2, a3⟩, kummerCocycle_eq ω0 (conj_apply_kummer_class geo.1 a2 (fix_root (Gal_mul_l _ _ a1) hd) hd2 (kω g a3).2)]
    simp
  refine ⟨W, tt / v ^ 2, ω, fun σ => L (sec σ), e, b, hW, c.hu, hω, he, fun σ h τ h' => ?_, ?_, fun σ h => ?_,
    fun g hg h => ?_, fun g σ a1 a2 a3 => ?_⟩
  · show L _ = L _ * L _
    rw [← mul _ _ (sH σ h) (sH τ h')]
    exact same _ _ _ (mul_mem h h') (over_mul₂ (s1 σ) (s1 τ)) (s1 _) (mul_apply_eq_self_of_fixed (sW σ h) (sW τ h')) (sW _ (mul_mem h h'))
  · have hrep := F.rep (K0 N 2 (N - 1)) 1 0 (fd_K0 hN _ _) le_rfl (one_mem _) (zero_mem _) one_ne_zero
      (by rw [zero_pow hN.ne']; exact zero_ne_one)
    obtain ⟨M, fM, hM⟩ := PolarisedDeformation.th2.sm_red_of_isRep hrep
    have : FiniteDimensional ℚ ℚ⟮p0.π v⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨M ⊔ ℚ⟮p0.π v⟯, inferInstance, fun σ h hσ => ?_⟩
    have hK := Gal_le N 2 (N - 1) (Gal_mul_r _ _ h)
    have h1 : ro F X0 (sec σ) = 1 := by
      rw [ro_eq_rd_V0_of_Stb c0 (sg σ h) (s1 σ) (s3 σ).1 (s2 σ), F.v0R σ hK]
      exact hM σ hK (Gal_anti le_sup_left hσ)
    have h2 : sec σ v = v := fix_pi1 p0 (s4 σ) hN hv (by rw [map_add, map_one, sW σ h]) c.one_add_mem_and_residue_eq_two.1
      (by rw [c.one_add_mem_and_residue_eq_two.2]; norm_num) ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (Gal_anti le_sup_right hσ) _
        (mem_adjoin_simple_self ℚ _))
    have h3 : sec σ ω = ω := fix_pi1 p0 (s4 σ) two_pos hω (sW σ h) hO (by rw [hπ]; simp)
      (fx2 _ _ (by rw [← pi_pow p0 (mem_of_pow two_pos (hω ▸ hO)), hω, hπ]))
    show L0 F X0 v e _ * _ = 1
    unfold L0
    rw [h1, diagUnit_one, ky_eq_one_of_fixed ω0 h3, ky_eq_one_of_fixed c.un (by rw [map_div₀, map_pow, h2, s2, constant_one₃, one_mul]), iu_one_eq_one]
    simp
  · obtain ⟨h1, h2⟩ := key _ σ h (s1 σ) (sW σ h)
    have h3 := det_sq c hi (sH σ h) (s1 σ) (h1.trans h2.symm)
    rw [h1, ← Units.val_pow_eq_pow_val, mul_pow, pow_right_comm, iu_pow_eq_one_of_pow_eq_one two_pos (kω _ (sW σ h)).1, one_pow, mul_one,
      Units.val_pow_eq_pow_val] at h3
    exact h3
  · have h1 : (F.rhob g).val.trace = (ro F X0 g).val.trace := (Matrix.trace_units_conj' X0 _).symm
    rw [h1, Matrix.trace_fin_two, (ad g hg h).1, (ad g hg h).2, add_zero]
  · obtain ⟨h1, h2⟩ := key g σ a1 a2 a3
    obtain ⟨k1, k2⟩ := c.ku a3
    obtain ⟨k3, k4⟩ := kω g a3
    refine ⟨_, _, k1, k3, k2, k4, ?_⟩
    rw [L0, mul_inv_eq_iff_eq_mul] at h1
    rw [L1, ← eq_mul_inv_iff_mul_eq, ← inv_pow, ← iu_inv_of_pow_eq_one hN k1] at h2
    rw [trace_rhob_eq_add_of_diagonal c (c.dg' ⟨σ, a1, a2, a3⟩), h1, h2]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    rw [coe_rootReductionUnit j hN k1, coe_rootReductionUnit j two_pos k3, coe_rootReductionUnit j hN (by rw [inv_pow, k1, inv_one])]
    ring

end TotallyRealModularity.D.t
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt MemPowersMod ActsOnRootsOfUnityByPow GK kc tt rd gn)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx IsDiagonalGL)
noncomputable section
namespace TotallyRealModularity.D.o
open DworkFamily.M.MonodromyDecompositionGroup (constant_mul₂ constant_one₂ constant_pow mul_ap ap_inv inv_ap)
open DworkFamily.M.MonodromyTraceIdentity (io rootReduction_mul rootReduction_one rootReduction_pow rootReduction_ne_zero isPrimitiveRoot_rootReduction reduced_root_of_unity_action_eq_diagonal exists_decomposition_elt_scaling exists_tau)
variable {N p f : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : RankTwoDworkFamily N p j J) (hN : RankTwoDworkParameters N)
  {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin 2) (kl p)}

theorem big (hi : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (h5 : 5 ≤ p) (hf : p ^ f ≡ 1 [MOD N]) (Y : GL (Fin 2) (kl p))
    (h : ∀ s : GL (Fin 2) (kl p), HasFrobeniusFixedEntries (p ^ f) s → s.val.det = 1 → ∃ g ∈ C0 hN.1, rr hN.1 F Y g = s) : Mon F (p ^ f) Y := by
  have tr : ∀ g, (rr hN.1 F Y g).val.trace = (F.rhob g.1).val.trace := fun g => by
    simpa [conjResidualRep_apply₃] using tr_conj Y⁻¹ (F.rhob g.1)
  have dt : ∀ g, (rr hN.1 F Y g).val.det = (F.rhob g.1).val.det := fun g => by
    simpa [conjResidualRep_apply₃] using det_conj Y⁻¹ (F.rhob g.1)
  refine ⟨fun s hs ds => ?_, fun g hg => ?_, fun g σ hg ho => ?_⟩
  · obtain ⟨g, hg, e⟩ := perf h5 ((GeometricSubgroup₃ hN.1).map (rr hN.1 F Y)) (fun a b a1 a2 b1 b2 => by
      obtain ⟨x, hx, rfl⟩ := h a a1 a2
      obtain ⟨y, hy, rfl⟩ := h b b1 b2
      exact ⟨_, comm_ge hN.1 hx hy, by simp⟩) s hs ds
    exact ⟨g.1, hg, by rw [← e, conjResidualRep_apply₃]; group⟩
  · refine four (f := f) h5 (rr hN.1 F Y ⟨g, hg⟩) (FrobeniusFixedSubfield₃ (kl p) p f).toAddSubgroup fun s a b _ => ?_
    obtain ⟨x, -, rfl⟩ := h s a b
    rw [← map_mul, tr]
    exact F.ratG _ (_ * x : G0 N 2 (N - 1) hN.1).2 f hf
  · by_contra hne
    have := four (f := f) h5 (rr hN.1 F Y ⟨g, hg⟩) ⊥ fun s a b _ => by
      obtain ⟨x, hx, rfl⟩ := h s a b
      rw [← map_mul, tr, AddSubgroup.mem_bot]
      by_contra ht
      have := t.det_eq hi F hN (by omega) (⟨g, hg⟩ * x : G0 N 2 (N - 1) hN.1).2 (σ := σ) (fun c => by
        have : x.1 (kc c) = kc c := hx c
        show g (x.1 _) = _
        rw [this, ho]) ht
      rw [← dt, map_mul, Units.val_mul, Matrix.det_mul, b, mul_one, dt] at this
      exact hne this
    apply GL2_det_entries_ne_zero (rr hN.1 F Y ⟨g, hg⟩)
    simp only [AddSubgroup.mem_bot] at this
    simp [this]

end TotallyRealModularity.D.o
end
end
