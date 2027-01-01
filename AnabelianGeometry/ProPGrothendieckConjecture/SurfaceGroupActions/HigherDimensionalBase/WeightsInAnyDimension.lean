import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImageReduction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.EmbeddingExtension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Localisation
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.C AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
theorem nonempty_algHom_of_integral_finiteType (k R B : Type) [Field k] [IsAlgClosed k] [CommRing R] [CommRing B] [Nontrivial B] [Algebra k R] [Algebra R B] [Algebra k B] [IsScalarTower k R B]
    [Algebra.FiniteType k R] [Algebra.IsIntegral R B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  have hP := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) M
  let := Ideal.Quotient.field (M.comap (algebraMap R B))
  let := Ideal.Quotient.field M
  have : Module.Finite k (R ⧸ M.comap (algebraMap R B)) := finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsIntegral (R ⧸ M.comap (algebraMap R B)) (B ⧸ M) := Algebra.IsIntegral.quotient
  have : IsScalarTower k (R ⧸ M.comap (algebraMap R B)) (B ⧸ M) := .of_algebraMap_eq fun c => congrArg (Ideal.Quotient.mk M) (IsScalarTower.algebraMap_apply k R B c)
  have : Algebra.IsIntegral k (B ⧸ M) := Algebra.IsIntegral.trans (R ⧸ M.comap (algebraMap R B))
  exact ⟨(IsAlgClosed.lift : (B ⧸ M) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M)⟩
theorem nonempty_px_of_isAlgClosed (k : Type) {Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {d : ℕ} (t : Fin d → Ω) : Nonempty (RationalPoints₂ k t) :=
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range t)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range t, rfl⟩)
  nonempty_algHom_of_integral_finiteType k (Algebra.adjoin k (Set.range t)) (integralClosure (Algebra.adjoin k (Set.range t)) Ω)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
theorem we_of_cyclotomic_weights_le_one (A : Subgroup Z.E) (H : ∀ (O : OpenSubgroup Y.Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧
    (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧ Z.HoldsNearOne A fun e => ∀ u v : O, (v : Y.Q) = Z.κ e u → ψ v = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ m * Z.pr e • ψ u}) : Z.HasWeightsZeroOne₂ A := by
  intro O l hl
  obtain ⟨U, hU⟩ := exists_openSubgroup_kappa_mapsTo Z O
  have := H O (MonoidHom.mk' (fun u => .ofAdd (l u)) fun u v => by
    rw [← ofAdd_add]; congr 1; simpa using (hl.2.2.2 u u.2 v v.2).2) (continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 hl.2.1))
  obtain ⟨m, hm, e⟩ : ∃ m ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1, ∀ u : O, m u = l u := by
    refine Submodule.span_induction (p := fun ψ _ => ∃ m ∈ Z.WeightHomSpan₂ A O 0 ⊔ Z.WeightHomSpan₂ A O 1, ∀ u : O, m u = ψ u) ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ this
    · rintro ψ ⟨c, a, w, hw, T, k⟩
      obtain ⟨m, hm, e⟩ := exists_zc_one_extend O ψ c a
      have : m ∈ Z.WeightHomSpan₂ A O w := Submodule.subset_span ⟨hm, U ⊓ T, fun x hx hT u hu => ⟨hU x hT.1 u hu, by
        rw [e ⟨_, hU x hT.1 u hu⟩, e ⟨u, hu⟩]; exact k x hx hT.2 _ _ rfl⟩⟩
      refine ⟨m, ?_, e⟩
      interval_cases w
      exacts [Submodule.mem_sup_left this, Submodule.mem_sup_right this]
    · rintro _ _ - - ⟨m, hm, e⟩ ⟨n, hn, f⟩
      exact ⟨m + n, add_mem hm hn, fun u => by simp [e, f]⟩
    · rintro a _ - ⟨m, hm, e⟩
      exact ⟨a • m, Submodule.smul_mem _ _ hm, fun u => by simp [e]⟩
  have z : ∀ u ∈ O, (l - m) u = 0 := fun u hu => sub_eq_zero.2 (e ⟨u, hu⟩).symm
  rw [← sub_add_cancel l m]
  refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr z, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
    U, fun x _ hx u hu => ⟨hU x hx u hu, ?_⟩⟩)) hm
  · rw [z a ha, z b hb, z _ (mul_mem ha hb)]; simp
  · rw [z u hu, z _ (hU x hx u hu), show Z.pr x • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p] _), mul_zero]
end ProPGrothendieck.SurfaceActionLimitTower.M
