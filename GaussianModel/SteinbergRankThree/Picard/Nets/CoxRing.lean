import GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import GaussianModel.SteinbergRankThree.Picard.Nets.Sections.Main
import GaussianModel.SteinbergRankThree.Picard.Slices.Defs

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Filter

variable [Datum] (σ : Scale) (ι : Type) [Fintype ι]

abbrev Width : Type := {w : ℝ // 0 < w}

abbrev Scalars : Type := Width → σ → (ι → G) → (ι → Hs) → Cl

abbrev piPolar : Polarisation (ι → Hs) (ι → Γ) := .pi fun _ => polarisation

theorem polar_eq : Line.polar (ι → G) (piPolar ι) = 2 • ∑ a, Line.canon a := by
  ext : 3 <;> simp [polarisation, ← Finset.prod_pow, ← pow_mul]

@[simp] theorem polar_mem_admissible : Line.polar _ (piPolar ι) ∈ admissible ι := polar_eq ι ▸ nsmul_mem (sum_mem fun a _ => canon_mem a) 2

end SteinbergRankThree.Picard
