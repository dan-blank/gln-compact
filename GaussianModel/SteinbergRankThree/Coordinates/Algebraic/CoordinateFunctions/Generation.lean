import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Value
import GaussianModel.SteinbergRankThree.Coordinates.Values.Continuity
import GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set
open scoped Pointwise

variable [Datum] {σ : Scale} {K M : Lin} [Tensor K] [Tensor M] {B ε : ℝ} {β : Addr → ℝ}

namespace Pattern
variable {p : Pattern M} {l : Label M ℝ} {Q : Set (Reader M)}

namespace Fresh
variable (f : p.Fresh l)
include f

theorem pull (g u) : (p.pull g u).Fresh l := ⟨f.uniform, let ⟨S, T, s, t, d, o, m⟩ := f.apart; ⟨S, T, s, t, d, o.pull g u, m⟩⟩

def reader (τ : ℝ) (b : IsBoundedThickness β) : Reader M :=
  { p with
    degree := p.degreeAt τ, degree_pos := p.degreeAt_pos τ, height := 1, height_pos := one_pos, thick := p.thickAt τ, isThickness := p.isThickness_thickAt τ
    label := l, uniform := f.uniform, apart := let ⟨S, T, s, t, d, o, m⟩ := f.apart; ⟨S, T, s, t, d, o.sub, m⟩
    probe := β, isThickness_fixedThickness := b.1, mass_testElement := mass_pos b.1 b.pos }

end Fresh

theorem ReadBy.mono (r : p.ReadBy Q) {Q'} (s : Q ⊆ Q') : p.ReadBy Q' := fun v _ c ε e =>
  let ⟨n, i, q, m, h⟩ := r v c ε e; ⟨n, i, q, fun k => s (m k), h⟩

theorem ReadBy.map (r : p.ReadBy Q) (j : SitedFieldEmbedding M K) : (p.map j).ReadBy ((·.map j) '' Q) := fun v _ c ε e =>
  let ⟨n, i, _, m, h⟩ := r v c ε e; ⟨n, i, _, fun k => ⟨_, m k, rfl⟩, fun k => h (k.comp j)⟩

end SteinbergRankThree.Coordinates.Pattern
