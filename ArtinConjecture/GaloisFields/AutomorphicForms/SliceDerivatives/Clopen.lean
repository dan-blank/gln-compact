import ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.OneParameterSubgroup
import ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Statement
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem ev_cont (w : RamanujanSelberg.Pl k) : Continuous (fun a : RamanujanSelberg.Ad k => a.2 w) :=
  (RestrictedProduct.continuous_eval w).comp continuous_snd

theorem cpt_cont (w : RamanujanSelberg.Pl k) : Continuous (fun x : RamanujanSelberg.G k r => (cpt w x).val) := by
  show Continuous fun x : RamanujanSelberg.G k r => x.val.map (fun a : RamanujanSelberg.Ad k => a.2 w)
  exact Units.continuous_val.matrix_map (ev_cont w)

theorem localAbsDet_mul (x y : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : localAbsDet (x * y) w = localAbsDet x w * localAbsDet y w := by
  unfold localAbsDet; rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]

theorem absDetAtPlace_mul (x y : RamanujanSelberg.G k r) (v : (ArtinGalois.PW.places k).V) : avF (x * y) v = avF x v * avF y v := by
  unfold avF; split_ifs <;> simp only [localAbsDet_mul] <;> ring

def IntegralInvertibleElements (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) : Set (RamanujanSelberg.G k r) :=
  {y | ∀ i j, (∀ w, (y.val i j).2 w ∈ w.adicCompletionIntegers k) ∧ ∀ w, ((y⁻¹).val i j).2 w ∈ w.adicCompletionIntegers k}

theorem isOpen_Wi : IsOpen (IntegralInvertibleElements k r) := by
  have hO : IsOpen {a : RamanujanSelberg.Ad k | ∀ w, a.2 w ∈ w.adicCompletionIntegers k} :=
    (RestrictedProduct.isOpen_forall_mem (fun w => AutomorphicRepresentationsGL.int_open w)).preimage continuous_snd
  have e : IntegralInvertibleElements k r = ⋂ i, ⋂ j, ((fun y : RamanujanSelberg.G k r => y.val i j) ⁻¹' {a : RamanujanSelberg.Ad k | ∀ w, a.2 w ∈ w.adicCompletionIntegers k} ∩
      (fun y : RamanujanSelberg.G k r => (y⁻¹).val i j) ⁻¹' {a : RamanujanSelberg.Ad k | ∀ w, a.2 w ∈ w.adicCompletionIntegers k}) := by
    ext y; simp [IntegralInvertibleElements]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · exact hO.preimage ((Units.continuous_val).matrix_elem i j)
  · exact hO.preimage ((Units.continuous_val.comp continuous_inv).matrix_elem i j)

theorem one_mem_integralInvertibleElements : (1 : RamanujanSelberg.G k r) ∈ IntegralInvertibleElements k r := by
  intro i j
  simp only [inv_one, Units.val_one, Matrix.one_apply, and_self]
  intro w
  split_ifs
  · exact (w.adicCompletionIntegers k).one_mem
  · exact (w.adicCompletionIntegers k).zero_mem

end ArtinGaloisProofs.SliceDerivativeRegularity
