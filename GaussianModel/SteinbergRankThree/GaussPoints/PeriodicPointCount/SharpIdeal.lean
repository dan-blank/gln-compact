import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.SimpleZeros
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Lagrange.Defs
import GaussianModel.SteinbergRankThree.Surface.Sections
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} (k : Kernel R)

def Kernel.cell (g : 𝔾) : Cell 𝓜.Fn := .piece ⊤ (tr 𝓜 g k.B) (tr 𝓜 g k.B) (k.a / 20)

structure Sharp where
  d : k.Diagonal (k.a / 100)
  T : Frame 𝓜.Fn 𝔾 𝓜.P
  (α Ψ : Profile 𝔾)
  ε : ℝ
  L : Lagrange 𝓜.v T α Ψ {u | dist (tr 𝓜 u k.B) k.B ≤ k.a / 100} ε
  mem : T ∈ 𝓜.v.frames
  fits : R.Fits T α
  ne_zero : α ≠ 0
  fits' : R.Fits L.T' L.β
  small : ε ≤ 1 / 100
  support : tsupport Ψ ⊆ Set.range G.toGt
  area : 99 / 100 ≤ Ψ.area
  cls : Forward ((101 / 100 : ℝ) • 𝓜.v.H - 𝓜.v.variety.cls (𝓜.v.pad T α))
  t : ℝ≥0
  crude {x} (𝓢 : Setting 𝓜 x) (φ) : Within 𝓢 (t • d.ρ⁻¹.toNNReal • plain 𝓢 (𝓜.act φ d.A)) (Z.exp φ.1.1 / 100)
  vanishes (g) : ∃ E, (Cell.smul t (k.cell g)).Vanishes 𝓜.v E ∧ ε < E 1

namespace Sharp
variable {k} (s : Sharp k)

def A : 𝓜.Fn.Sub Unit := s.T.K 𝓜.v.pt s.α
def A' : 𝓜.Fn.Sub Unit := s.L.T'.K 𝓜.v.pt s.L.β

def ρ : ℝ := s.T.unit * s.α.area
def ρ' : ℝ := s.L.T'.unit * s.L.β.area

theorem pos : 0 < s.ρ := mul_pos s.T.unit_pos (area_pos.2 s.ne_zero)
def order (π : Path 𝓜) (φ : W.pairs) : ℝ≥0∞ := ⨅ j,
  .ofReal (s.ρ * (95 / 100 * s.ρ'))⁻¹ * ordOf (97 / 100 * (s.ρ * s.ρ')) (π.share (s.L.Z j) (𝓜.act φ s.A ⊔ s.A')) +
    s.t * (.ofReal s.d.ρ⁻¹ * ordOf (s.d.ρ * (k.a / 6)) (π.share s.d.D (𝓜.act φ s.d.A ⊔ tr 𝓜 (s.L.g j) k.B)))

end Sharp

end SteinbergRankThree.Gauss.Count
