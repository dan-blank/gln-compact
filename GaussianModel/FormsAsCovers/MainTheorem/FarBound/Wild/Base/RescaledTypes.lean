import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleValues
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.NullPartSurjection

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent QuaternionForms Grand.Variety Grand.Limit Submodule Topology Words
open Tiles (Space)
open Filter (Tendsto atTop)
open scoped ENNReal

variable {G Arr B N : Type} {V : Bound.Flat.Values} {L : Layout G Arr B} {r : ℝ}

abbrev rescale (X : Ops G V) (r : ℝ) : Ops G (scaled V r) := 
  ⟨{ M := X.M, module := X.space.module, finite := ENNReal.mul_ne_top ENNReal.ofReal_ne_top X.space.finite, act := X.space.act }, X.op⟩

theorem type_rescale (X : Ops G V) (p : 0 ≤ r) : (rescale X r).type = r • X.type := funext fun _ => ENNReal.toReal_ofReal_mul _ _ p

end FormsAsCovers.Summit.Far.Wild.Base
