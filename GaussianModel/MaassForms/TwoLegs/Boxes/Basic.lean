import GaussianModel.MaassForms.TwoLegs.Boxes.Defs

noncomputable section
namespace Maass.Legs
open GaussianFoundations Filter Topology Finset MeasureTheory NumberField NumberField.mixedEmbedding
open GaussianFoundations.Ideles hiding Class fine box jumps
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} {s ε : ℝ}

namespace Pattern
variable (P : Pattern L (mixedSpace F)) {z z' : Adele F} {w : Idele F}

def mass : ℝ := volume.real {y | P y ≠ ⊤} / covol F

theorem mass_pos : 0 < P.mass :=
  div_pos (ENNReal.toReal_pos (frequently_ae_iff.1 P.pos) P.bounded.measure_lt_top.ne) (covol_pos F)

end Pattern

end Maass.Legs
