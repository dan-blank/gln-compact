import GaussianModel.Foundations.Integers.Main
import GaussianModel.MaassForms.TwoLegs.Square.Sections

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rules Lin.Sub Filter Topology

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow} {ι : Type} [Finite ι] {ε : ℝ} {K : L.Sub Unit}

variable (N : Cover Θ Z)

theorem HasSections.mono {X : L.Sub ι} {δ : ℝ} (k : rk K < 1) (l : ε ≤ δ) : HasSections K ε X → HasSections K δ X :=
  fun ⟨S, c, p, q⟩ => ⟨S, c, by linarith, by nlinarith⟩

variable [HasCopies L]

end Maass.Legs.Square
