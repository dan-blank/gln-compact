import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.TropicalClasses
import GaussianModel.SteinbergRankThree.Picard.Minors.KernelsCurrents

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter Topology

variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {χ : Poly ι →ₗ[ℝ] ℝ} {T : Finset (Poly ι)} {s t : ℝ}

variable (M : Mesh ι)

def Mesh.Represents (p : Poly ι) (F : Kernel ι κ) : Prop := ∀ o : Germ ι, ∃ F₀, (∀ x, ∀ᶠ g in o.𝒰, F g o.v x = F₀ x) ∧ o.res p = o.kernel M F₀

end SteinbergRankThree.Picard.Minors
