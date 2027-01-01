import Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
structure GaloisRepresentationFacts : Prop where
  bn : T.ChebotarevBrauerNesbitt
  cliff : T.Cliff
  lat : T.Lat
  cmf : T.CompositumIsCMField₂
  pol : T.PolarizationComparison
  fr : T.FrOps
  satGal : T.SatGal
  satSMO : T.SatSMO
  parOps : T.ParOps
  satOps : T.SatOps
  wtOps : T.WtOps
variable {n l : ℕ} [Fact l.Prime]
theorem ForAlmostAllPrimes₂.and {p q : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) (h' : ForAlmostAllPrimes₂ q) : ForAlmostAllPrimes₂ fun P => p P ∧ q P := by
  obtain ⟨B, h⟩ := h; obtain ⟨B', h'⟩ := h'
  exact ⟨B ∪ B', fun P m o => ⟨h P m fun p hp => o p (Finset.mem_union_left _ hp),
    h' P m fun p hp => o p (Finset.mem_union_right _ hp)⟩⟩
theorem ForAlmostAllPrimes₂.mono {p q : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) (i : ∀ P, P.IsMaximal → p P → q P) : ForAlmostAllPrimes₂ q :=
  h.imp fun _ h P m o => i P m (h P m o)
theorem ae_off (l : ℕ) (hl : l.Prime) : ForAlmostAllPrimes₂ fun P => (l : Zb) ∉ P :=
  ⟨{l}, fun _ _ o => o l (Finset.mem_singleton_self _) hl⟩
theorem isRep_genericFibre {H : Subgroup G} {ρ : Rep n (Ol l)} (h : IsRep H ρ) : IsRepQ H (gen ρ) :=
  ⟨fun a ha b hb => by simp [gen, h.1 a ha b hb], h.2⟩
theorem IsRepQ.mono {H H' : Subgroup G} {R : Rep n (Ql l)} (h : IsRepQ H R) (i : H' ≤ H) : IsRepQ H' R :=
  ⟨fun a ha b hb => h.1 a (i ha) b (i hb), h.2.mono i⟩
theorem semisimple_of_irreducible₈ {H : Subgroup G} {R : Rep n (Ql l)} (h : Irr H R) : IsSemisimpleOn₂ H R := fun V hV => by
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun _ _ v hv => by simp [(Submodule.mem_bot _).1 hv], isCompl_top_bot⟩
theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := IntermediateField.fixingSubgroup_le h
variable (K : GaloisRepresentationFacts) (P : GalP)
include P in
theorem isGal {π : FC n} (hn : 0 < n) (h : π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e) (l : ℕ) [Fact l.Prime] (ι) :
    IsGal π l ι (π.r l ι) := Classical.epsilon_spec (P.polarizedGaloisRepExistence₂ n π l ι hn h)
include K in
theorem IsGal.fr {π : FC n} {ι} {r : Rep n (Ol l)} (h : IsGal π l ι r) : HasFr π.k ι (gen r) π.sat :=
  K.satGal.2 n l π ι _ (isRep_genericFibre h.rep) ((ae_off l Fact.out).mono fun Q _ hl hQ => h.ne Q hQ hl)
include K P in
theorem iso_r {π : FC n} (hn : 0 < n) (h : π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e) {ι} {R : Rep n (Ql l)}
    (hR : IsRepQ (Gal π.k) R) (hs : IsSemisimpleOn₂ (Gal π.k) R) (hf : HasFr π.k ι R π.sat) :
    Iso (Gal π.k) R (gen (π.r l ι)) :=
  have g := isGal P hn h l ι
  K.bn n l _ ι _ _ _ π.fd hR (isRep_genericFibre g.rep) hs g.ss hf (g.fr K)
theorem eps_ne (g : G) : eps l g ≠ 0 := by
  unfold AutomorphyLiftingStatement.eps
  rw [map_ne_zero]
  exact fun h => (cyclotomicCharacter Qb l g.toRingEquiv).ne_zero (Subtype.ext h)
theorem toGL_val {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : IsUnit M) : (toGL M).val = M :=
  Classical.epsilon_spec (p := fun g : GL (Fin n) A => g.val = M) h
theorem cyclotomicTwist_val₃ (R : Rep n (Ql l)) (a : ℤ) (g : G) : (twE R a g).val = eps l g ^ a • (R g).val := by
  refine toGL_val ?_
  rw [Algebra.smul_def]
  exact ((zpow_ne_zero a (eps_ne g)).isUnit.map _).mul (R g).isUnit
def dualRep₂ (R : Rep n (Ql l)) : Rep n (Ql l) := fun g => toGL (R g)⁻¹.valᵀ
theorem dualRep_val (R : Rep n (Ql l)) (g : G) : (dualRep₂ R g).val = (R g)⁻¹.valᵀ :=
  toGL_val ((Matrix.isUnit_transpose _).2 (R g)⁻¹.isUnit)
theorem C9.or_val {m : ℕ} (d : C9 m) {π : Cusp d.1.k (Fin m)} (h : π.IsRegularAlgebraic) :
    (d.or π).1 = ⟨d.1.k, d.1.fd, π⟩ := by rw [C9.or, dif_pos h]
theorem FC.mk_inj {k : Fld} {fd} {π π' : @Cusp k _ { to_finiteDimensional := fd } (Fin n) _ _ _}
    (h : (⟨k, fd, π⟩ : FC n) = ⟨k, fd, π'⟩) : π = π' := by cases h; rfl
section
variable {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin n)}
include K
theorem regularAlgebraic_dual (h : π.IsRegularAlgebraic) : π.dual.IsRegularAlgebraic := h.elim fun a h => ⟨_, (K.wtOps F n π).2.2.1 a h⟩
theorem regularAlgebraic_conj (h : π.IsRegularAlgebraic) (σ : F ≃+* F) : (π.cj σ).IsRegularAlgebraic := by
  rw [(K.wtOps F n _).2.2.2.1] at h ⊢
  intro τ
  have e : τ = (τ.comp σ.symm.toRingHom).comp σ.toRingHom := by ext; simp
  rw [((K.wtOps F n _).1 τ).1, e, ((K.wtOps F n π).1 _).2.2.2.2.2 σ, ← ((K.wtOps F n π).1 _).1]
  exact h _
end
include K
theorem rc_iff {m : ℕ} {F E₀ : Fld} {π : C9 m} : (automorphicGaloisModel m).RC F E₀ π ↔
    TR F ∧ ImaginaryQuadratic E₀ ∧ π.1.k = F ⊔ E₀ ∧ π.1.IsRegularAlgebraicConjSelfDualCM := by
  refine and_congr_right fun hF => and_congr_right fun hE => and_congr_right fun hk => ?_
  obtain ⟨_, _, cm, -⟩ := K.cmf F E₀ hF hE
  have cm' : IsCMField π.1.k := by
    obtain ⟨⟨k, fd, π⟩, ra⟩ := π
    obtain rfl : k = F ⊔ E₀ := hk
    exact cm
  show (if h : IsCMField π.1.k then _ else _) = π.or _ ↔ _
  rw [dif_pos cm', Subtype.ext_iff, C9.or_val _ (regularAlgebraic_conj K π.2 _), C9.or_val _ (regularAlgebraic_dual K π.2)]
  exact ⟨fun h => ⟨cm', π.2, FC.mk_inj h⟩, fun ⟨_, _, h⟩ => by rw [h]⟩
theorem sd_iff {m : ℕ} {F : Fld} {π : C9 m} : (automorphicGaloisModel m).SD F π ↔ TR F ∧ π.1.k = F ∧ π.1.IsRegularAlgebraicSelfDual := by
  refine and_congr_right fun hF => and_congr_right fun hk => ?_
  show π = π.or _ ↔ _
  rw [Subtype.ext_iff, C9.or_val _ (regularAlgebraic_dual K π.2)]
  refine ⟨fun h => ⟨?_, π.2, (FC.mk_inj h).symm⟩, fun ⟨_, _, h⟩ => by rw [h]⟩
  cases hk; exact hF.2
theorem racsdc_of_pol {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {π : FC n} (hk : π.k = F ⊔ E₀) (h : π.Pol) :
    π.IsRegularAlgebraicConjSelfDualCM := by
  refine h.resolve_right fun h => ?_
  obtain ⟨_, _, cm, -⟩ := K.cmf F E₀ hF hE
  obtain ⟨k, fd, π⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  have : IsTotallyReal ↥(F ⊔ E₀) := h.1
  obtain ⟨w⟩ : Nonempty (InfinitePlace ↥(F ⊔ E₀)) := inferInstance
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w) (IsTotallyReal.isReal w)
theorem auto_iff {m : ℕ} {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {ι} {R : Rep m (Ol l)} :
    (automorphicGaloisModel m).Auto F E₀ l ι R ↔ Aut (F ⊔ E₀) ι (gen R) :=
  ⟨fun ⟨π, h, e⟩ => ⟨π.1, h.2.2.1, .inl ((rc_iff K).1 h).2.2.2, e⟩, fun ⟨π, hk, h, e⟩ =>
    have h' := racsdc_of_pol K hF hE hk h
    ⟨⟨π, h'.2.1⟩, (rc_iff K).2 ⟨hF, hE, hk, h'⟩, e⟩⟩
theorem racsdc_of_sat {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {π : FC n} (hn : 0 < n) (hk : π.k = F ⊔ E₀)
    (ra : π.π.IsRegularAlgebraic) {s : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal E₀) (h : ForAlmostAllPrimes₂ fun Q => π.sat (s • Q) =
      (π.sat Q).map fun α => α⁻¹ * (GaloisComparison.qq (F ⊔ E₀) Q : ℂ) ^ ((n : ℤ) - 1)) : π.IsRegularAlgebraicConjSelfDualCM := by
  obtain ⟨_, _, cm, -, -, -, -, hc⟩ := K.cmf F E₀ hF hE
  obtain ⟨k, fd, π⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  refine ⟨cm, ra, K.satSMO n _ fd _ _ ?_⟩
  have S := K.satOps n _ fd π
  refine ((S.1.and (S.2.2.1 s (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv (hc s hs hs'))).and h).mono fun Q _ h => ?_
  rw [h.1.1, h.1.2, h.2, ← Nat.cast_pred hn, zpow_natCast]
end AutomorphicRepresentationsGL
