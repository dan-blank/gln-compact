import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

def GeometricCocycles (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) :
    Submodule (EllAdicAlgClosure l) (X.G → m → EllAdicAlgClosure l) where
  carrier := {z | (∀ g : X.G, g.1 ∉ HE.barPart (K := K) p X.G → z g = 0) ∧ (∀ g : X.G, g.1 ∈ GeometricProLKernelSet p l X → z g = 0) ∧
    (∀ g h : X.G, g.1 ∈ HE.barPart (K := K) p X.G → h.1 ∈ HE.barPart (K := K) p X.G → z (g * h) = z g + (W g).val.mulVec (z h)) ∧
    ContinuousOn z {g : X.G | g.1 ∈ HE.barPart (K := K) p X.G}}
  add_mem' := by
    rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    refine ⟨fun g hg => by simp [a1 g hg, b1 g hg], fun g hg => by simp [a2 g hg, b2 g hg], fun g h hg hh => ?_, a4.add b4⟩
    simp only [Pi.add_apply, a3 g h hg hh, b3 g h hg hh, Matrix.mulVec_add]; abel
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun g h _ _ => by simp, continuousOn_const⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, a3, a4⟩
    refine ⟨fun g hg => by simp [a1 g hg], fun g hg => by simp [a2 g hg], fun g h hg hh => ?_, a4.const_smul c⟩
    simp only [Pi.smul_apply, a3 g h hg hh, Matrix.mulVec_smul, smul_add]

def IsCocycleConjugation (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (g₀ : X.G)
    (T : GeometricCocycles p l X W →ₗ[EllAdicAlgClosure l] GeometricCocycles p l X W) : Prop :=
  ∀ z (h : X.G), h.1 ∈ HE.barPart (K := K) p X.G → (T z).1 h = (W g₀).val.mulVec (z.1 (g₀⁻¹ * h * g₀))

end AffineCurveCorrespondences
end G
end PadicSections
