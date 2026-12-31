import ArtinConjecture.GaloisFields.Parts.Part01Key09
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicApproximationCoords
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

def ec (p : InfinitePlace k) : p.Completion ≃+* ℂ :=
  NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)

def ιp (p : InfinitePlace k) (x : ℂ) : RamanujanSelberg.Ad k :=
  (Pi.single (M := fun w : InfinitePlace k => w.Completion) p ((ec p).symm x), 0)

theorem jC_val_apply (p : InfinitePlace k) (A : GL (Fin r) ℂ) (i j : Fin r) :
    (complexPlaceInclusion₂ p A).val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j + ιp p (A.val i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j) :=
  rfl

end ArtinGaloisProofs.AdelicApproximationCoords
