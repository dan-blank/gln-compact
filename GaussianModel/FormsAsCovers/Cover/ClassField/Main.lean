import GaussianModel.FormsAsCovers.Cover.ClassField.FiniteDimension
import GaussianModel.FormsAsCovers.FibrePowers.Points.Fibration
import GaussianModel.AllRanks.AmbientModel.Existence
import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Conjugation
import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.PowerAveraging

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.Count Filter Topology Powers Powers.Points Powers.Shtuka
open GaussianFoundations.Laurent (Op)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L} {Z : GaussianFoundations.Flow}

namespace Receives
variable (h : Receives n F) (𝓜 : F.Moderate) (𝓣 : F.Two)

abbrev ground : Ground L n where
  F := F.Sq
  const := F.sqConst
  φ := F.sqScaling
  into := ⟨_, _, CoverField.toPow_const (le_bar F) graphs.far⟩
  one := h.emb
  one_const := h.emb_const
  one_flow := h.emb_flow

end Receives

end FormsAsCovers.Cover.ClassField
