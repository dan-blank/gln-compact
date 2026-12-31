import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.PotentialAutomorphy
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ}
theorem cyclotomic_complexConjugation (h : IsCx c) : eps l c = -1 := by
  obtain ⟨φ, h⟩ := h
  have : ((cyclotomicCharacter Qb l c.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = -1 := by
    refine (PadicInt.ext_of_toZModPow).1 fun m => ?_
    rw [cyclotomicCharacter.toZModPow, map_neg, map_one]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ l ^ m = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    have l0 : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have : NeZero (l ^ m) := ⟨l0⟩
    have n1 : ‖φ t‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) l0
    obtain ⟨d, hd⟩ : l ^ m ∣ (-1 : ZMod (l ^ m)).val + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by simp)
    refine mul_right_cancel₀ t.ne_zero ?_
    rw [← pow_succ, hd, pow_mul, hz, one_pow]
    refine φ.injective ?_
    show φ (c t * t) = φ 1
    rw [map_mul, h, Complex.conj_mul', n1]; simp
  simp [eps, this]
section
variable {A : Type} [Field A] {r r' : Rep n A} {μ μ' : G → A} {e : A}
theorem polAt_iso (h : Plus F k) (hc : IsCx c) (i : Iso (Gal k) r r') (m : ∀ g ∈ Gal F, μ g = μ' g)
    (p : PolAt k r μ c e) : PolAt k r' μ' c e := by
  obtain ⟨p1, p2, J, s, d, p⟩ := p
  obtain ⟨X, hX⟩ := i
  refine ⟨p1, m c (P.cx h hc) ▸ p2, X⁻¹.valᵀ * J * X⁻¹.val, ?_, ?_, fun g hg => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, s, Matrix.mul_assoc, Matrix.mul_smul,
      Matrix.smul_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have := (GeneralLinearGroup.det_ne_zero X⁻¹)
    exact mul_ne_zero (mul_ne_zero this d) this
  · have e : ∀ g ∈ Gal k, X⁻¹.val * (r' g).val = (r g).val * X⁻¹.val := fun g hg => by
      rw [hX g hg, ← Units.val_mul, ← Units.val_mul]; congr 1; group
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_assoc _ _ (r' _).val, e g hg,
      e _ (P.conj_mul_conj_mem_gal h hc hg), Matrix.transpose_mul, ← m g (gal_anti (P.le h) hg), ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← p g hg]
    simp only [Matrix.mul_assoc]
end
def IsRegularAlgebraicConjSelfDualTwist (π : FC n) (e : ℤ) : Prop := π.π.IsRegularAlgebraic ∧ π.cc = π.π.dual.twAbs e
structure Cx : Prop where
  W : WeilGroupTheorems
  gr : GlobRec
  B : Bas
  G0 : GlobP0
variable (X : Cx)
include X
theorem Cx.K : GaloisRepresentationFacts := galoisRepresentationFacts_of_weilGroupTheorems X.W X.B X.G0
theorem of_sd {π : FC n} [NumberField F] (h : Plus F π.k) {e : ℤ} (ev : IsCMField π.k → Even e) (s : IsRegularAlgebraicConjSelfDualTwist π e) :
    ∃ χ : Hecke F, IsPolarizedPair₂ π F χ ∧ ∀ (l : ℕ) [Fact l.Prime] ι, IsGaloisCharacterOfHecke ι χ (nu l π.k e n) := by
  obtain ⟨χ, a1, a2, a3, a4⟩ := ex_chi X.W X.gr h e n
  have sg : ∀ v, ∃ c, IsCx c ∧ (χ.re v (-1) : ℂ) = dl ℂ π.k c ^ n := fun v => by
    obtain ⟨φ, hφ⟩ := ext_emb v.1.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    refine ⟨c, ⟨φ, hc⟩, a3 v c ⟨φ, ?_, hc⟩ (P.cx h ⟨φ, hc⟩)⟩
    rw [show φ.comp (algebraMap F Qb) = v.1.embedding from RingHom.ext hφ, InfinitePlace.mk_embedding]
  have s1 : IsCMField π.k → ∀ v, χ.re v (-1) = (-1) ^ n := fun cm v => Units.ext (by
    obtain ⟨c, hc, e⟩ := sg v
    rw [e, dl_eq_neg_one_of_not_mem_gal (P.complexConj_not_mem_gal_of_isCMField h cm hc)]; simp)
  refine ⟨χ, ⟨⟨h, fun v v' => ?_, _, a2, s.2 ▸ ⟨.refl _ _, fun _ _ _ h => h⟩⟩, fun cm => ⟨s1 cm, ?_⟩⟩, a1⟩
  · rcases h.2.1 with t | cm
    · obtain ⟨c, hc, e⟩ := sg v
      obtain ⟨c', hc', e'⟩ := sg v'
      exact Units.ext (by rw [e, e', quadraticCharacter_of_mem (complexConj_mem_gal_and_sq t hc).1, quadraticCharacter_of_mem (complexConj_mem_gal_and_sq t hc').1])
    · rw [s1 cm, s1 cm]
  · obtain ⟨a, rfl⟩ := ev cm
    exact ⟨a, fun x => by rw [a4, two_mul]⟩
theorem fr0 {π : FC n} {r : Rep n (Ol l)} (a : IsRep (Gal π.k) r)
    (h : ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP) :
    HasFr π.k ι (gen r) π.sat :=
  X.K.satGal.2 n l π ι _ (isRep_genericFibre a) ((ae_off l Fact.out).mono fun Q _ hl hQ => h Q hQ hl)
theorem iso0 {π : FC n} {r r' : Rep n (Ol l)} (h : IsGal0 π l ι r) (h' : IsGal0 π l ι r') :
    Iso (Gal π.k) (gen r) (gen r') :=
  X.K.bn n l _ ι _ _ _ π.fd (isRep_genericFibre h.rep) (isRep_genericFibre h'.rep) h.ss h'.ss (fr0 X h.rep h.ne) (fr0 X h'.rep h'.ne)
theorem rc_uniq [NumberField F] {χ : Hecke F} {ν ν'} (h : IsGaloisCharacterOfHecke ι χ ν) (h' : IsGaloisCharacterOfHecke ι χ ν') :
    ∀ g ∈ Gal F, ν g = ν' g := fun _ hg =>
  GaloisRepresentationBasics.dense_frob X.W.cheb inferInstance h.1.2.2 h'.1.2.2 ((ae_off l Fact.out).mono fun P hP hl φ hφ =>
    have m : φ⁻¹ ∈ (ptk F P hP).W := inv_mem (Subgroup.subset_closure hφ)
    ι.injective ((h.2 P hP hl ⟨_, m⟩).trans (h'.2 P hP hl ⟨_, m⟩).symm)) hg
variable (H : PolarizedGaloisRepExistenceWtDivFour)
include H
theorem ex0 (hn : 0 < n) {π : FC n} (h : Plus F π.k) {e : ℤ} (ev : IsCMField π.k → Even e) (s : IsRegularAlgebraicConjSelfDualTwist π e) :
    (∃ ρ, IsGal0 π l ι ρ) ∧ ∀ ρ, IsGal0 π l ι ρ → IsTotallyOddPolarized π.k (gen ρ) (nu l π.k (1 - n + e) n) := by
  have := P.fd h
  have := nf F
  obtain ⟨χ, p, r⟩ := of_sd X h ev s
  obtain ⟨ρ, ν, a, b, d⟩ := H n π F χ l ι hn s.1 p
  exact ⟨⟨ρ, b⟩, fun ρ' b' c hc => polAt_iso h hc (iso0 X b b')
    (fun g hg => by rw [rc_uniq X a (r l ι) g hg, nu_add]) (d c hc)⟩
end AutomorphicRepresentationsGL.La
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ} {R R' : Rep n (Ql l)} {μ : G → Ql l} {e : ℤ}
theorem iso_cyclotomicTwist {H : Subgroup G} (h : Iso H R R') (a : ℤ) : Iso H (twE R a) (twE R' a) :=
  h.imp fun X h g hg => Units.ext (by simp [cyclotomicTwist_val₃, h g hg])
theorem regularAlgebraic_cuspForm_twist_abs_int (K : GaloisRepresentationFacts) {π : FC n} (h : π.π.IsRegularAlgebraic) (a : ℤ) : (π.π.twAbs a).IsRegularAlgebraic := by
  rw [(K.wtOps _ n _).2.2.2.1] at h ⊢
  intro τ
  obtain ⟨M, h1, h2⟩ := h τ
  refine ⟨M.map (· + a), h1.map (add_left_injective _), ?_⟩
  rw [inf_tw _ K, h2, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => by simp; ring
def IsAutomorphicConjSelfDualTwist (k : Fld) (e : ℤ) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) : Prop :=
  ∃ (π : FC n) (ρ : Rep n (Ol l)), π.k = k ∧ IsRegularAlgebraicConjSelfDualTwist π e ∧ IsGal0 π l ι ρ ∧ Iso (Gal k) R (gen ρ)
variable (X : Cx)
include X
variable (H : PolarizedGaloisRepExistenceWtDivFour) (hn : 0 < n)
include H hn
omit H hn in
theorem sd_shift {π : FC n} (s : IsRegularAlgebraicConjSelfDualTwist π e) (a : ℤ) : IsRegularAlgebraicConjSelfDualTwist ⟨π.k, π.fd, π.π.twAbs a⟩ (e + 2 * a) := by
  refine ⟨regularAlgebraic_cuspForm_twist_abs_int X.K s.1 a, ?_⟩
  have c1 : FC.cc ⟨π.k, π.fd, π.π.twAbs a⟩ = π.cc.twAbs a := by
    by_cases cm : IsCMField π.k
    · rw [FC.cc, FC.cc, dif_pos cm, dif_pos cm]; exact ArthurClozelStrongLifting.cusp_conj_twAbs _ _ _
    · rw [FC.cc, FC.cc, dif_neg cm, dif_neg cm]
  refine c1.trans ?_
  show _ = (π.π.twAbs a).dual.twAbs _
  rw [s.2, twAbs_dual, twAbs_add, twAbs_add]
  exact congrArg _ (by push_cast; ring)
omit H hn in
theorem sat_shift' (π : FC n) (a : ℤ) : ForAlmostAllPrimes₂ fun P => (π.sat P).map (· * (GaloisComparison.qq π.k P : ℂ) ^ (-a)) =
    FC.sat ⟨π.k, π.fd, π.π.twAbs a⟩ P := by
  refine ((X.K.satOps n π.k π.fd π.π).2.1 a).mono fun P _ h => ?_
  rw [Complex.ofReal_intCast, ← Int.cast_neg, Complex.cpow_intCast] at h
  exact h.symm
theorem shift (h : Plus F k) (ev : IsCMField k → Even e) (a : ℤ) (p : IsAutomorphicConjSelfDualTwist k e ι R) :
    IsAutomorphicConjSelfDualTwist k (e + 2 * a) ι (twE R a) := by
  obtain ⟨π, ρ, rfl, s, g, i⟩ := p
  have s' := sd_shift X s a
  obtain ⟨ρ', g'⟩ := (ex0 (ι := ι) X H hn (π := ⟨π.k, π.fd, π.π.twAbs a⟩) h
    (fun c => (ev c).add (even_two_mul a)) s').1
  refine ⟨⟨π.k, π.fd, π.π.twAbs a⟩, ρ', rfl, s', g', (iso_cyclotomicTwist i a).trans ?_⟩
  obtain ⟨t1, t2, t3⟩ := (X.K.fr n l _ ι _ _ π.fd (isRep_genericFibre g.rep) (fr0 X g.rep g.ne)).2.2.2.2.1 a
  exact X.K.bn n l _ ι _ _ _ π.fd t1 (isRep_genericFibre g'.rep) (t2 g.ss) g'.ss
    ((X.K.fr n l _ ι _ _ π.fd t1 t3).2.1 _ (sat_shift' X π a)) (fr0 X g'.rep g'.ne)
omit hn
end AutomorphicRepresentationsGL.La
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ}
theorem norm_eps (g : G) : ‖eps l g‖ = 1 := by
  have b : ∀ g, ‖eps l g‖ ≤ 1 := fun g => let ⟨e, h, _⟩ := eps_res (l := l) g; h ▸ mem_padicClosureIntegers_iff_norm_le_one₂.1 e.2
  have := congrArg norm (GaloisComparison.eps_mul l g g⁻¹)
  rw [mul_inv_cancel, GaloisComparison.eps_one, norm_one, norm_mul] at this
  nlinarith [b g, b g⁻¹, norm_nonneg (eps l g), norm_nonneg (eps l g⁻¹)]
variable (X : Cx) (H : PolarizedGaloisRepExistenceWtDivFour)
include X H
end AutomorphicRepresentationsGL.La
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory La
variable {n l : ℕ} [Fact l.Prime]
section
variable {A : Type} [Field A] {H H' : Subgroup G} {r s : Rep n A}
theorem irr_iso (i : Iso H r s) (h : Irr H r) : Irr H s := fun V st => by
  obtain ⟨X, hX⟩ := i
  have := h (V.comap X.val.mulVecLin) fun g hg v hv => by
    have := st g hg _ hv
    rw [hX g hg] at this
    simpa [mulVec_mulVec, Matrix.mul_assoc] using this
  have sj : Function.Surjective X.val.mulVecLin := fun y => ⟨X⁻¹.val *ᵥ y, by simp [mulVec_mulVec]⟩
  rw [← Submodule.map_comap_eq_of_surjective sj V]
  exact this.imp (fun e => by rw [e, Submodule.map_bot]) fun e => by
    rw [e, Submodule.map_top, LinearMap.range_eq_top.2 sj]
end
end AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory La LocalLiftingRing
variable {n l : ℕ} [Fact l.Prime] {F k E₀ : Fld} {ι : Ql l ≃+* ℂ}
theorem tr_exp {E : Type} [Field E] [CharZero E] {A N : Mat n E} {s : E} (hN : IsNilpotent N)
    (h : A * N = s • (N * A)) (c : E) : (A * IsNilpotent.exp (c • N)).trace = A.trace := by
  have z : ∀ Y : Mat n E, Y * N = s • (N * Y) → (Y * N).trace = 0 := fun Y h => by
    have p : ∀ j : ℕ, Y ^ j * N = s ^ j • (N * Y ^ j) := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
          ← pow_succ, mul_assoc]
    have q : ∀ m : ℕ, ∃ t : E, (Y * N) ^ m = t • (N ^ m * Y ^ m) := fun m => by
      induction m with
      | zero => exact ⟨1, by simp⟩
      | succ m ih =>
        obtain ⟨t, ih⟩ := ih
        exact ⟨t * s ^ (m + 1), by
          rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (Y ^ m), ← pow_succ, p, mul_smul_comm, smul_smul,
            ← mul_assoc, ← pow_succ]⟩
    obtain ⟨m, hm⟩ := hN
    obtain ⟨t, ht⟩ := q m
    exact (isNilpotent_trace_of_isNilpotent ⟨m, by rw [ht, hm]; simp⟩).eq_zero
  obtain ⟨m, hm⟩ := hN
  rw [IsNilpotent.exp_eq_sum (k := m + 1) (by rw [smul_pow, pow_succ N, hm]; simp), Finset.sum_range_succ', mul_add,
    trace_add, Finset.mul_sum, trace_sum, Finset.sum_eq_zero fun j _ => ?_]
  · simp
  · rw [mul_smul_comm, smul_pow, mul_smul_comm, trace_smul, trace_smul, pow_succ N, ← mul_assoc, z _ ?_]
    · simp
    · rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc]
theorem tr_of_par {x : Pt} {r : Rep n (Ql l)} (nl : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r) {w} (hw : w ∈ x.W) :
    ι (r w).val.trace = chP x (wdPar x ι fun g => (r g).val) w := by
  obtain ⟨c, e⟩ := (GaloisRepresentationBasics.wd_spec nl hr).awd.w ⟨w, hw⟩
  have := congrArg trace e
  rw [tr_exp (WeilDeligneRep₂.nil _) (WeilDeligneRep₂.rel _ _)] at this
  rw [wdPar, P.character_par]
  simp only at this
  rw [this]
  simp [ch, subgroupExtendByZero₃, hw, WeilDeligneRep₂.map, trace]
end AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
end
end
