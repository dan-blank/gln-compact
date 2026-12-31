import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import GaussianModel.LanglandsGroup.PrimeLabels.FrobeniusCycles
import GaussianModel.LanglandsGroup.Group.Chebotarev
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.UnitarySpectra

open Filter Topology Matrix Function NumberField IsDedekindDomain
open GaussianFoundations.Motives (GalQ Qbar)
open ModelCorollaries.Statement (Rep)
open GaussianFoundations LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Unique.UniquenessHypothesesOverField

theorem irr {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} (ρ : Rep G d) (h : IrrOn Set.univ ρ) : ModelCorollaries.Statement.IsIrreducible fun g => (ρ g).1 := by
  refine ⟨h.1, fun V hV => ?_⟩
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := V.comap (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
  let T := toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let P := W.starProjection
  have a (g : G) : P * T (ρ g).1 * P = T (ρ g).1 * P := by
    ext1 x
    exact Submodule.starProjection_eq_self_iff.2 (hV g _ (W.starProjection_apply_mem x))
  have s : star P = P := (isSelfAdjoint_starProjection W).star_eq
  obtain ⟨c, hc⟩ := h.2 (T.symm P) fun g _ => EquivLike.injective T (by
    have := congrArg star (a g⁻¹)
    rw [val_inv, ← star_eq_conjTranspose, map_star] at this
    simp only [star_mul, star_star, s, ← mul_assoc] at this
    simp only [map_mul, StarAlgEquiv.apply_symm_apply]
    rw [← this, a])
  have e : P = c • 1 := by rw [← T.apply_symm_apply P, hc]; simp
  by_cases z : c = 0
  · refine .inl (eq_bot_iff.2 fun x hx => ?_)
    have : P (WithLp.toLp 2 x) = WithLp.toLp 2 x := Submodule.starProjection_eq_self_iff.2 hx
    rw [e, z] at this
    simpa using this.symm
  · refine .inr (eq_top_iff.2 fun x _ => ?_)
    have : P (WithLp.toLp 2 x) ∈ W := W.starProjection_apply_mem _
    rw [e] at this
    exact (V.smul_mem_iff z).1 this

theorem real_mem {Z : Flow} {T : Subgroup Z} (o : IsOpen (T : Set Z)) (t : ℝ) : Z.real t ∈ T := by
  have : IsClopen (Z.real ⁻¹' (T : Set Z)) := IsClopen.preimage ⟨T.isClosed_of_isOpen o, o⟩ Z.continuous_real
  have := this.eq_univ ⟨0, by simp⟩
  exact (Set.eq_univ_iff_forall.1 this) t

theorem phase_real (Z : Flow) (t : ℝ) : Z.phase (Z.real t) = 1 := by simp [Flow.phase_apply, Flow.real_neg]
theorem phase_ker {Z : Flow} {z : Z} (h : z ∈ Z.ker) : Z.phase z = z := by simp [Flow.phase_apply, (Z.mem_ker).1 h]

theorem FTwin.add {ι G G' : Type} [Group G] [Group G'] {F : ι → G → Prop} {F' : ι → G' → Prop} {f g : G → ℂ} {f' g' : G' → ℂ}
    (a : SameFrobeniusEigenvalues F F' f f') (b : SameFrobeniusEigenvalues F F' g g') : SameFrobeniusEigenvalues F F' (f + g) (f' + g') := by
  filter_upwards [a, b] with v a b u u' h h' k
  simp only [Pi.add_apply, a u u' h h' k, b u u' h h' k]

variable (M M' : Model) {E : Type} [Field E] [NumberField E] (Λ : Labels M.N E) (Λ' : Labels M'.N E)

end GeneralLinearForms.Unique.UniquenessHypothesesOverField
