import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Defs
import GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
noncomputable section
namespace SteinbergRankThree.Surface.Var.RationalField
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.RationalField Φ} {F : S.full.Ground} {φ φ' : Φ} {T T' T'' W W' : Frame Ω G P}
  {ψ : Profile G}

variable (R) in
def Takes (φ : Φ) (T T' : Frame Ω G P) (ψ : Profile G) : Prop := R.act φ (T.K v.pt ψ) = T'.K v.pt ((R.scaling φ).app ψ)

variable (R) in
structure Pair (F : S.full.Ground) (φ : Φ) (T T' : Frame Ω G P) : Prop where
  mem : T ∈ F.frames
  mem' : T' ∈ F.frames
  width : T'.width = (R.scaling φ).scale * T.width
  sites : T'.sites = T.sites
  space : R.act φ T.space = T'.space

variable (R) in
structure Conj (F : S.full.Ground) (φ : Φ) (T T' : Frame Ω G P) : Prop extends Pair R F φ T T' where
  K (χ : Profile G) : R.Takes φ T T' χ

end SteinbergRankThree.Surface.Var.RationalField
