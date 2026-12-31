import GaussianModel.Foundations.Sheaves.Reduction.Basic
import GaussianModel.Foundations.Slopes.Morphism

noncomputable section
namespace GaussianFoundations
open Lin.Sub Reduction
variable {L : Lin} [World L] [Reductions L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {U V : L.Div} {D : ι → L.Div} {E : κ → L.Div}
  {f f' : L.Map ι κ}

theorem Lin.Map.Mor.reduces (m : f.Mor D E) (dis : U ⊓ V = 0) (hD : ∀ i, -U ≤ D i) (hE : ∀ k, E k ≤ U) :
    Reduces (red V) f (act (red V) f) := reduces_of_deg (fun _ _ => rel_graph) m.bundle_graph₃ m.deg_eq dis hD hE

theorem Lin.Map.Mor.reduces_zero (m : f.Mor D E) (dis : U ⊓ V = 0) (hD : ∀ i, -U ≤ D i) (hE : ∀ k, E k ≤ U - V) (p : PosDiv V) :
    Reduces (red V) f fun _ => 0 := reduces_zero_of_deg (fun _ _ => rel_graph) m.bundle_graph₃ m.deg_eq dis hD hE p

end GaussianFoundations
