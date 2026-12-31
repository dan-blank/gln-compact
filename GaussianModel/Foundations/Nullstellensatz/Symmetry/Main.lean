import GaussianModel.Foundations.Nullstellensatz.Symmetry.Classical
import GaussianModel.Foundations.Nullstellensatz.Symmetry.Grading
import GaussianModel.Foundations.Nullstellensatz.Symmetry.MaximaOrbit
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import GaussianModel.Foundations.Statement.Nullstellensatz.GaloisSymmetry
import GaussianModel.Foundations.Galois.CompactGaloisGroups.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois MeasureTheory _root_.GaussianFoundations.Flag Set
open scoped RealInnerProductSpace

namespace Symmetry
variable {K L Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {M : MatrixGroup G} {P : Spins} {β : ℝ} {ξ : M.E}
  {i : SitedFieldEmbedding K L} {γ : Galois.Action G L} {u : Label L G} {C : RankOneConstantFlag K}

theorem transfer (j : SitedFieldEmbedding L Ω) {ρ C : RankOneConstantFlag L} (h : IsState (P.sites {0}) ρ) :
    IsState (P.sites {0}) (img j.toEmb ρ) ∧ P.Φ 2 (img j.toEmb C) (img j.toEmb ρ) = P.Φ 2 C ρ :=
  have e := Map.isEmb_ofEmb (ι := Unit) j.toEmb
  ⟨⟨fun t => j.on (h.on t), IsWeight.map h.bounded _, (e.mean ρ).trans h.mean⟩, by
    simp only [Spins.Φ, ← P.img_statePower h.bounded, e.pair, entropy, e.law]⟩

variable (s : P.IsSpin i γ u)
include s

variable [TopologicalSpace.MetrizableSpace G]

end Symmetry

end GaussianFoundations.Nullstellensatz
