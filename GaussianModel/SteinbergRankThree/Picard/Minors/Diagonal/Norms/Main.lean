import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.TropicalFunctions
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.LogarithmicGap

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function
open scoped NNReal

variable [Datum]

namespace Norms

variable {f g F m a : (Fin 2 → Hs) → ℝ} {v : Corner (Fin 2)} (γ : GL (Fin 3) ℚ_[ℓ]) {ξ η : (Fin 2 → Hs) → Fin 3 → Cl} {i j : Fin 3}

def Alike (f g : (Fin 2 → Hs) → ℝ) : Prop := ∀ v : Corner _, f - g ∈ v.nulls

theorem Alike.symm (h : Alike f g) : Alike g f := fun v => by simpa using neg_mem (h v)

theorem Alike.trans (h : Alike f g) (k : Alike g F) : Alike f F := fun v => by simpa using add_mem (h v) (k v)

end Norms

open Norms

variable (z : Fin 2 → Hs)

end SteinbergRankThree.Picard.Minors
