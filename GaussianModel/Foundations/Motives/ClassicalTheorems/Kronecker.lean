import GaussianModel.Foundations.Motives.ClassicalTheorems.SixExponentials
import GaussianModel.Foundations.Hecke.CompactDual
import GaussianModel.Foundations.Hecke.Characters
import GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl

noncomputable section
namespace GaussianFoundations.Motives.Classic
open Filter Topology Set

def bohr : Filter ℝ := comap (fun t ω => Circle.exp (ω * t)) (𝓝 1) ⊓ atTop

instance : bohr.NeBot := by
  have := neBot_inf_comap_iff_map'.2 (mapClusterPt_one_atTop_pow fun ω => Circle.exp ω)
  refine @Tendsto.neBot _ _ _ _ _ (.inf (tendsto_comap_iff.2 (tendsto_comap.congr fun n => ?_)) tendsto_natCast_atTop_atTop) this
  ext1 ω; simp [mul_comm ω, Circle.exp_natCast_mul]

variable {p : Fin 3 → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime) {s : Fin 3 → Multiset ℂ} (unit : ∀ a, ∀ z ∈ s a, ‖z‖ = 1)
  (alg : ∀ a, ∀ z ∈ s a, IsAlgebraic ℚ z) {ε : ℝ} (pos : 0 < ε)
include inj prime unit alg pos

end GaussianFoundations.Motives.Classic
