import GaussianModel.SteinbergRankThree.Frames.TightSystems.RationalJetSystems

namespace SteinbergRankThree.Surface.Var.Symmetries
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.Symmetries Φ} {t : Finset Φ} {κ ρ ρ' : ℝ}

theorem Reaches.mono (r : R.Reaches t ρ) (l : ρ ≤ ρ') : R.Reaches t ρ' := fun w p ε e =>
  (r w p ε e).mono fun _ ⟨X, x, d⟩ => ⟨X, x, d.mono (by gcongr)⟩

end SteinbergRankThree.Surface.Var.Symmetries
