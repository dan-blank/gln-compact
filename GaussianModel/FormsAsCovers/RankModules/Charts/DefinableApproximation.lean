import GaussianModel.FormsAsCovers.RankModules.Charts.Basic
import GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks

noncomputable section
namespace FormsAsCovers.Labels.Chart
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Hall.Angles Filter Topology
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre exc_img_img_le)

section
variable {D : Type*} [Category D] [Preadditive D] {A B N : D} {L : Lin} (Φ : Chart N L)

@[simp] theorem sub_zero : Φ.sub (0 : B ⟶ N) = ⊥ := by
  simpa [show Φ.op (0 : N ⟶ N) = 0 from Φ.op.map_zero] using Φ.sub_comp (0 : B ⟶ N) 0

variable [Ranked L]

end

variable {L : Lin} [Ranked L] {I : Type} {𝒱 : Filter I}

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {N : D} {A B Q : I → D}

variable [𝒱.NeBot] (Φ : LimChart N L σ 𝒱)

variable {𝔽 : Formulas N} {X Y : L.Sub Unit}

end FormsAsCovers.Labels.Chart
