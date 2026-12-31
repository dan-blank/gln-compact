import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Code
import GaussianModel.Foundations.Sheaves.Reduction.Primes
import GaussianModel.Foundations.Categories.RescaledCodes.HiddenLimitDivisors
import GaussianModel.Foundations.Categories.RescaledCodes.FiniteOffsetTestObjects

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge LimitCategory
variable {Z : Flow}

section
variable {C P : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {W : C}
  {X X' Y : Subobject W}

theorem dist_chart_ofSubobject {L : Lin} [Ranked L] (c : Chart L W) (X Y) : dist (c (auxiliaryTransform X)) (c (auxiliaryTransform Y)) = distance X Y := by
  simp only [dist_eq_rk, ← c.map_sup, ← c.map_inf, c.rk_eq, distance_eq]

end

namespace Family
variable {F : Family Z} (G : F.RescaledLimit) {π : AnyPrimes Z} {τ : Twists F.C π.P}

variable (F) in
def Homogeneous : Prop := ∀ z z' u, distance (F.A (z * u)) (F.A (z' * u)) = distance (F.A z) (F.A z')

theorem Homogeneous.limit (h : F.Homogeneous) {u : ℕ → Z} {B : Z → Subobject (G.Λ.strict.obj F.copies)} (t : ∀ z, G.Λ.HasSubobjectLimit (fun n => F.A (z * u n)) (B z))
    (z z') : distance (B z) (B z') = distance (F.A z) (F.A z') :=
  tendsto_nhds_unique ((t z).tendsto_distance (t z')) (tendsto_const_nhds.congr fun _ => (h ..).symm)

namespace IsAnyCode
variable (h : F.IsAnyCode π τ)
include h

theorem continuous_limit : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (G.A z) (G.A z') < ε := fun _ e =>
  (h.continuous _ (half_pos e)).imp fun _ d => ⟨d.1, fun z z' l =>
    (le_of_tendsto' ((G.to_A z).tendsto_distance (G.to_A z')) fun _ => (d.2 _ _ (by simpa)).le).trans_lt (half_lt_self e)⟩

theorem height_limit : ∃ c, ∀ z, Statement.height (G.A z) ≤ c * Z.exp z := h.height_le.imp fun _ l z =>
  (G.to_A z).height_le (G.subbundle z) tendsto_const_nhds (.of_forall fun n => (div_le_iff₀ (G.ξ n).exp_pos).2 ((l _).trans_eq (by simp [mul_assoc])))

theorem linear {L : Lin} [World L] (K : Completion G.Λ.D L) {s w} (M : FiniteOffsetProbes {s} fun z => K.chart s w (auxiliaryTransform (G.A z))) :
    RiemannRochFamily.Family.Linear ⟨L, fun z => K.chart s w (auxiliaryTransform (G.A z))⟩ := by
  refine M.linear (Set.countable_singleton s) (fun _ => K.on_chart ..) (fun _ => K.chart_mem_bdl ..) (Metric.uniformContinuous_iff.2 ?_) ?_
  · simpa only [dist_chart_ofSubobject] using h.continuous_limit G
  · exact (h.height_limit G).imp fun _ l z => by rw [K.ht_chart _ _ (subbundle_iff.1 (G.subbundle z)), size_ofSubobject]; exact l z

end IsAnyCode
end Family
end GaussianFoundations.Cat
