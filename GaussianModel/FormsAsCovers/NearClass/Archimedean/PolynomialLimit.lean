import GaussianModel.FormsAsCovers.NearClass.Archimedean.NormBound
import GaussianModel.FormsAsCovers.SheafTests.Main

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X rename)

noncomputable section

variable {P Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {k : ℕ} {z W D e m ξ η : P → ℝ} {α β : Fin k → P → ℝ} {g : P → Λ} {Θ : Poly P}

def nearTest (T : Sheaves P) (ζ : ℕ → Poly P) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ := limUnder (hyperfilter ℕ) fun j => T.op (ζ j) χ M

variable {κ : Type} {F : Setup Y} {τ G : P → ℝ} {u : κ → P → ℝ} {K B : ℝ} {ζ : ℕ → Poly P}

variable {V : Type} [AddCommGroup V] [Module ℝ V]

end
end FormsAsCovers.Near.Arch
