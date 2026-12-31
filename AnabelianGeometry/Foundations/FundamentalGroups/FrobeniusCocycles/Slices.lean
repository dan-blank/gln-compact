import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FactorFibres
import AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

variable {l : ℕ} [Fact l.Prime] {g : ℕ}
variable {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]

def Bad (D : FoxMatrixLiftData l g G G₀) (s : Tor l (Fin 3 → T0 l g)) : Prop :=
  ¬ Good (D.B (pb (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) 0) 1 s) (pb (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) 1) 1 s) (pb (AddMonoidHom.single (fun _ : Fin 3 => T0 l g) 2) 1 s))
end PadicSections.G.Kal
