import GaussianModel.SteinbergRankThree.Frames.BaseChange.Defs
import GaussianModel.SteinbergRankThree.Surface.Extension
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface

variable [Datum] {Z Z' : Flow} {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {W : Weil Z} {σ : Action Z K} {f : Z' →ₜ* Z}
  {onto : Function.Surjective f} {pos : ∀ z, Z.pos (f z) = Z'.pos z}

def Weil.under : (W.comap f onto pos).pairs →ₜ* W.pairs where
  toFun φ := ⟨(f φ.1.1, φ.1.2), W.mem_pairs.2 ((W.comap f onto pos).mem_pairs.1 φ.2)⟩
  map_one' := Subtype.ext (Prod.ext (map_one f) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul f ..) rfl)
  continuous_toFun := (((map_continuous f).prodMap continuous_id).comp continuous_subtype_val).subtype_mk _

@[simp] theorem Weil.coe_under (φ : (W.comap f onto pos).pairs) : (under φ).1 = (f φ.1.1, φ.1.2) := rfl

end SteinbergRankThree
