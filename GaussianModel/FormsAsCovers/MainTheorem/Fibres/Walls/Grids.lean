import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Main
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Polarisations
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.BaseCoordinates

noncomputable section
namespace FormsAsCovers.Summit.Total
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField
open GaussianFoundations (Lin World)
open _root_.FormsAsCovers.Summit.Exact (IsBase Positions moved)
open FormsAsCovers.Near.Line (pt)
open Twin (π)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {L : Lin} [World L] [Arith L] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

abbrev withLine {P : Type} {r : ℕ} (s : Fin r → P → ℝ) : Fin (r + 1) → P × ℝ → ℝ := Matrix.vecCons pt (s · ∘ Prod.fst)

local notation "𝔷" => fun p => Chain.z (Pair.det (Prod.fst (place T p)))
local notation "𝔷′" => fun p => Chain.z (Chain.mirror (Pair.det (Prod.fst (place T p))))

end FormsAsCovers.Summit.Total
