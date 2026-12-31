import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {C : IntermediateField (Qb p) F}
def cq (g : RingAut (Qb p)) : ℚ_[p] := ((cyclotomicCharacter (Qb p) p g : ℤ_[p]ˣ) : ℤ_[p])
theorem isRationalCorrespondence₂_one : cq (p := p) 1 = 1 := by simp [cq]
theorem padicCyclotomicCharacter_mul (g h : RingAut (Qb p)) : cq (g * h) = cq g * cq h := by simp [cq]
theorem padicCyclotomicCharacter_ne_zero (g : RingAut (Qb p)) : cq g ≠ 0 := left_ne_zero_of_mul_eq_one ((padicCyclotomicCharacter_mul g g⁻¹).symm.trans (by rw [mul_inv_cancel, isRationalCorrespondence₂_one]))
theorem onConstants_of_restrict_eq {a : ConstantPreservingAutomorphisms (Qb p) F} {s : ConstantPreservingAut₃ (Qb p) C} (h : ∀ z : C, a.1.1 z = s.σ z) : OnK s a.1.2 := fun c => Subtype.ext ((h _).symm.trans (a.2 c))
theorem exists_restrict_aut_of_mapsTo (a : ConstantPreservingAutomorphisms (Qb p) F) (h : ∀ z ∈ C, a.1.1 z ∈ C) (h' : ∀ z ∈ C, a.1.1.symm z ∈ C) : ∃ s : ConstantPreservingAut₃ (Qb p) C, ∀ z : C, a.1.1 z = s.σ z :=
  ⟨⟨⟨⟨fun z => ⟨_, h z z.2⟩, fun z => ⟨_, h' z z.2⟩, fun z => Subtype.ext (a.1.1.symm_apply_apply _), fun z => Subtype.ext (a.1.1.apply_symm_apply _)⟩, fun _ _ => Subtype.ext (a.1.1.map_mul _ _),
    fun _ _ => Subtype.ext (a.1.1.map_add _ _)⟩, fun c => ⟨_, Subtype.ext (a.2 c)⟩, fun c => ⟨_, Subtype.ext (a⁻¹.2 c)⟩⟩, fun _ => rfl⟩
theorem exists_restrict_aut_adjoin_of_fixed {B : Set F} (a : ConstantPreservingAutomorphisms (Qb p) F) (h : ∀ z ∈ B, a.1.1 z = z) : ∃ s : ConstantPreservingAut₃ (Qb p) (adjoin (Qb p) B), ∀ z : adjoin (Qb p) B, a.1.1 z = s.σ z := by
  have k : ∀ a : ConstantPreservingAutomorphisms (Qb p) F, (∀ z ∈ B, a.1.1 z = z) → ∀ z ∈ adjoin (Qb p) B, a.1.1 z ∈ adjoin (Qb p) B := fun a h => (adjoin_le_iff (T := ((adjoin (Qb p) B).toSubfield.comap a.1.1.toRingHom).toIntermediateField
    fun c => show a.1.1 _ ∈ adjoin (Qb p) B from (a.2 c).symm ▸ IntermediateField.algebraMap_mem _ _)).2 fun z o => show a.1.1 z ∈ adjoin (Qb p) B from (h z o).symm ▸ subset_adjoin _ _ o
  exact exists_restrict_aut_of_mapsTo a (k a h) (k a⁻¹ fun z o => a.1.1.symm_apply_eq.2 (h z o).symm)
theorem tb_eq_of_forall_smul_eq {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (T : PicardTorsionBasis p Ω L) {x y : Fin T.w → ℚ_[p]} (h : ∀ c : ℚ_[p], T.b (c • x) = T.b (c • y)) : x = y := funext fun i => by_contra fun n => by
  have := (T.ker ((((p : ℚ_[p]) * (x i - y i))⁻¹) • (x - y))).1 (by rw [smul_sub, map_sub, h, sub_self]) i
  rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ (sub_ne_zero.2 n), norm_inv, Padic.norm_p, inv_inv] at this
  exact this.not_gt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
variable [IsAlgClosed F] (hC : Cv C ∅)
include hC
theorem exists_extend_aut_of_onConstants (s : ConstantPreservingAut₃ (Qb p) C) {g} (o : OnK s g) : ∃ a : ConstantPreservingAutomorphisms (Qb p) F, a.1.2 = g ∧ ∀ z : C, a.1.1 z = s.σ z :=
  have := hC.2.2.2.1
  have : IsAlgClosure C F := ⟨inferInstance, this⟩
  ⟨⟨(IsAlgClosure.equivOfEquiv F F s.σ, g), fun c => (IsAlgClosure.equivOfEquiv_algebraMap F F s.σ (algebraMap _ C c)).trans (congrArg _ (o c))⟩, rfl, IsAlgClosure.equivOfEquiv_algebraMap F F s.σ⟩
theorem germ_map_cyclotomic_twist_equivariant (ge : GermsNatural) (ka : CurveKummerClassStatement) (kb : KummerMapNaturality) (kc : AutomorphismSumsCorrespondences) : ∃ (T : PicardTorsionBasis p (Qb p) C) (e : (Fin T.w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C) (Θ : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] PadicGermSpace p (Qb p) F), Injective Θ ∧ Θ.range = GermSpanOfClasses p C ∧
    (∀ A ∈ RationalSpanOfAutomorphismsOver p id, ∀ B : End ℚ_[p] _, (∀ v, Θ (B v) = A (Θ v)) → IsRationalCorrespondence₂ T B) ∧ ∀ (a : ConstantPreservingAutomorphisms (Qb p) F) (s : ConstantPreservingAut₃ (Qb p) C), (∀ z : C, a.1.1 z = s.σ z) → ∀ v, Θ (ms T s v) = cq a.1.2 • ac p a (Θ v) ∧
      ∀ v', CarriesFunctionTo a.1.1 (e v).1 (e v').1 ↔ cq a.1.2 • v' = ms T s v := by
  obtain ⟨ff, ka⟩ := ka p F C hC
  obtain ⟨T⟩ := Pf.tb_holds₂ p (Qb p) C (.inl inferInstance) ff (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨⟨ξ, x⟩, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p (Qb p) (RatFunc (Qb p)) (AlgebraicClosure (RatFunc (Qb p))) ∅
  obtain ⟨e, km⟩ := ka ξ x T
  obtain ⟨-, ⟨f, hf⟩, nt⟩ := ge p F C hC
  let Θ := (GermSpanOfClasses p C).subtype ∘ₗ f.toLinearMap ∘ₗ e.toLinearMap
  have i : Injective Θ := Subtype.val_injective.comp (f.injective.comp e.injective)
  have g : ∀ v x, Gof (e v).1 x ↔ x = Θ v := fun v => hf _
  refine ⟨T, e, Θ, i, by simp [Θ, LinearMap.range_comp], fun A o B h => kc p F C hC ξ T e km A o B fun v x n => (g _ _).2 ((g _ _).1 n ▸ (h v).symm), fun a s h v => ?_⟩
  have m := fun v v' => (((nt C a hC (fun z o => h ⟨z, o⟩ ▸ Subtype.mem _) (e v) _ ((g v _).2 rfl)).2.1 (e v')).trans (g _ _))
  have k : Θ (ms T s v) = cq a.1.2 • ac p a (Θ v) := by
    rw [← map_smul, ← map_smul]
    exact ((m _ _).1 (by rw [map_smul]; exact kb p F C hC ξ T e a s km h v)).symm
  exact ⟨k, fun v' => (m v v').trans (by rw [← i.eq_iff, k, map_smul, (smul_right_injective _ (padicCyclotomicCharacter_ne_zero _)).eq_iff, eq_comm])⟩
omit hC
variable {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ} (h : IsCyclicCoveringOfLine y π d m) {i : padicAbsGaloisGroup p →* Au p} (i1 : ∀ σ c, i σ c = σ • c) (i2 : ∀ σ, Iso σ ↔ σ ∈ i.range)
def fl (L : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] L] : FinitePadicSubfield p := ⟨L.map (IsScalarTower.toAlgHom _ _ _), (L.equivMap _).toLinearEquiv.finiteDimensional⟩
include i1
theorem galois_apply_algebraMap_const (σ : padicAbsGaloisGroup p) (c : Qb p) : i σ (algebraMap _ _ c) = algebraMap _ _ (σ c) := (i1 σ _).trans (padicAbsGalois_smul_coe σ c)
include i2
theorem gk_iff_fixes_intermediateField (L : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] L] (σ : padicAbsGaloisGroup p) : IsIsometryFixingField (fl L) (i σ) ↔ ∀ c ∈ L, σ c = c :=
  ⟨fun o c n => (algebraMap _ ℂ_[p]).injective ((galois_apply_algebraMap_const i1 σ c).symm.trans (o.2 _ ⟨c, n, rfl⟩)), fun o => ⟨(i2 _).2 ⟨σ, rfl⟩, by rintro _ ⟨c, n, rfl⟩; exact (galois_apply_algebraMap_const i1 σ c).trans (congrArg _ (o c n))⟩⟩
include h
end ProPGrothendieck.AbsoluteGenusZero.N
