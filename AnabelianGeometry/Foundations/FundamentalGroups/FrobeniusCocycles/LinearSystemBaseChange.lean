import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.AugmentationIdeal

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

def Fn {k V : Type} [Field k] [AddCommGroup V] [Module k V] (la : k → k) (x y : Module.End k V) : Prop := ∀ z, ∀ v ∈ x.maxGenEigenspace z, y v = la z • v
end PadicSections.G.Kal
