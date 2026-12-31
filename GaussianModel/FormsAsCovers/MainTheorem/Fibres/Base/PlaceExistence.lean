import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.EffectiveThetas
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.ProfileEquations
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.CrossingWeights
import GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.FibreClasses

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Filter Topology MeasureTheory NumberField
open FormsAsCovers.Powers.Bands (IsTheta)
open FormsAsCovers.Period.Over (extra)
open Grand.Limit (units Divisors IsConvex)

section
variable {n : ℕ} [HasField n] [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [Divisors P] {c : P → Chain n} (k : IsChains c)
include k

theorem convex_legs : (IsConvex fun p => (c p).z) ∧ (IsConvex fun p => (c p).mirror.z) ∧ ∀ 𝔭, IsConvex (leg c 𝔭) ∧ IsConvex (leg (fun p => (c p).fieldMirror) 𝔭) := by
  have fast := Plain.leg_convex k.fixed fun b => Set.mem_of_eq_of_mem (funext fun p => (val_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).val)
  have slow := Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) fun b =>
    Set.mem_of_eq_of_mem (funext fun p => (val_fmirror_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).exponentFieldMirror.val)
  obtain ⟨𝔭⟩ : Nonempty (Ideles.Place (Fld n)) := inferInstance
  have scale {u : P → ℝ} (h : IsConvex fun p => u p / fdeg n) : IsConvex u :=
    Set.mem_of_eq_of_mem (funext fun p => (mul_div_cancel₀ _ (Link.field_degree_pos (n := n)).ne').symm) (Divisors.smul_mem (fdeg n).cast_nonneg h)
  exact ⟨scale (fast 𝔭).2.2, by simpa only [Chain.fieldMirror_z] using scale (slow 𝔭).2.2, fun 𝔭 => ⟨(fast 𝔭).2.1, (slow 𝔭).2.1⟩⟩

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Γ : LanglandsGroupTheory.Labels N (Fld n)} (S : Finset (Ideles.Place (Fld n))) (Fr : Ideles.DegOne (Fld n) → flow Γ)

def IsGood (G : Set (Chain (base n) × (ℕ → ℝ))) : Prop := ∀ ⦃P : Type⦄ [Divisors P] (y : P → Chain (base n) × (ℕ → ℝ)), (∀ p, y p ∈ G) → IsChains (fun p => (y p).1) →
  (∀ χ, (fun p => extra (y p).2 χ) ∈ units P) → Nonempty (Cover.Bands (n := base n) R Γ S Fr fun p => (y p).1)

variable {Fr} [NeZero n] [IsGauss (Fld n)] (le : legField L (base n) ≤ N.field) (group : Γ.group = Graph.Base.fixing le)
include group

local notation "𝔽" => CoverField.of N

end FormsAsCovers.Summit.Cover
