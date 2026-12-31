import GaussianModel.SteinbergRankThree.Separation.Orbit.DenseOrbits
import GaussianModel.SteinbergRankThree.Separation.Orbit.Ideals
import GaussianModel.SteinbergRankThree.Separation.Orbit.Transport
import GaussianModel.SteinbergRankThree.Frames.ExactModel.Defs

namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ}

variable (𝓜) in
def ModelHasUniformTests : Prop := Frame.HasUniformTests 𝓜.S.frames (Set.range G.toGt) (Set.range 𝓜.cm)

theorem ModelHasUniformTests.denseOrbits (h : 𝓜.ModelHasUniformTests) : 𝓜.v.DenseOrbits (Set.range G.toGt) :=
  (Frame.HasUniformTests.anti h 𝓜.v.subset le_rfl).denseOrbits ⟨1, map_one _⟩ <| (𝓜.dense (Classical.arbitrary Special).point).mono fun _ ⟨g, e⟩ =>
    e ▸ ⟨⟨_, 𝓜.cm.map_smul ..⟩, (𝓜.rational _).smul g⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} {N : NearModel W σ v}

theorem ComesFrom.ideals (c : 𝓜.ComesFrom N) (h : S.Ideals) : 𝓜.S.Ideals := h.full.of_hom c.hom 𝓜.frames_eq.ge

end SteinbergRankThree.Model
