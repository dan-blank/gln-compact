import GaussianModel.Foundations.Nullstellensatz.Symmetry.Defs
import GaussianModel.Foundations.Nullstellensatz.Spins.Power
import GaussianModel.Foundations.Nullstellensatz.Shadow.Entropy

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Symmetry
open Galois MeasureTheory _root_.GaussianFoundations.Flag Set Real
open scoped RealInnerProductSpace

variable {L Ω : Lin} [Tensor L] [Tensor Ω] {T : Type} [MeasurableSpace T] {f g : T → ℝ}

theorem bounded (u : Label L T) (h : Observable f) : ∃ a b, (flagOf u f).LawSupportedIn (Icc a b) :=
  let ⟨_, b⟩ := h.2; ⟨_, _, lawSupportedIn_flagOf u h measurableSet_Icc fun t => abs_le.1 (b t)⟩

theorem weight (u : Label L T) (h : Observable f) (p : ∀ t, 0 ≤ f t) : IsWeight (flagOf u f) :=
  let ⟨_, b⟩ := h.2; ⟨_, lawSupportedIn_flagOf u h measurableSet_Icc fun t => ⟨p t, (abs_le.1 (b t)).2⟩⟩

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (M : MatrixGroup G) (P : Spins) (β : ℝ) (u : Label L G) (ξ : M.E)

def energy : RankOneConstantFlag L := flagOf u fun g => 2 * (β * ⟪ξ, M g⟫)

def order : RankOneConstantFlag L := boltzmannNormalizedExp (energy M β u ξ)

def Ψ (μ : Measure G) (ξ : M.E) : ℝ := log (∫ g, exp (2 * (β * ⟪ξ, M g⟫)) ∂μ) - β * ‖ξ‖ ^ 2

def Coupled (C : RankOneConstantFlag L) : Prop :=
  ∃ w : Label L (G × G), w.map Prod.fst = u ∧ w.map Prod.snd = u.image (P.copy 1) ∧ C = flagOf w fun p => β * ⟪M p.1, M p.2⟫

variable {M P β u} {C ρ : RankOneConstantFlag L}

theorem Coupled.image (j : SitedFieldEmbedding L Ω) : Coupled M P β u C → Coupled M P β (u.image j.toEmb) (img j.toEmb C) := fun ⟨w, a, b, e⟩ =>
  ⟨w.image j.toEmb, by rw [← Label.image_map, a], by rw [← Label.image_map, b, Label.image_perm], e ▸ img_flagOf ..⟩

variable [CompactSpace G] [BorelSpace G] [Complete L]

theorem integrable {E : Type} [NormedAddCommGroup E] {f : G → E} (μ : Measure G) [IsFiniteMeasure μ] (c : Continuous f := by fun_prop) : Integrable f μ :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [TopologicalSpace.MetrizableSpace G] (c : Coupled M P β u C) (o : u.In (On (P.sites {0})))
include c o

end GaussianFoundations.Nullstellensatz.Symmetry
