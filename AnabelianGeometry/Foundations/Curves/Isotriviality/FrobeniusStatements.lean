import Mathlib
import AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

def CastelnuovoGenusBound : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
  ∀ (g l : ℕ) (x u : F) (D E : HDiv k F), IsGenus k F g → 1 ≤ l → 0 ≤ D → 0 ≤ E →
    D.deg = l → E.deg = l → x ∈ LSp D → u ∈ LSp E →
    LinearIndependent k (fun a : ℕ × Fin l => x ^ a.1 * u ^ (a.2 : ℕ)) → g ≤ (l - 1) ^ 2

end PadicSections.G.Mv
