import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WignerLemma
import Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.SquareIntegrableClasses
import Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.AutomorphicFunctions
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.WignerCasimirEigenvalue
open ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN Frm IsSmoothForm rightDerivative Form dExt dCod SqI formSmoothing)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem harmonicDatum_placeMap_eq_self (i : (A0 E n).I) : wI (A0 E n) i = i := Subtype.ext (InfinitePlace.mk_embedding (i : AutomorphicRepresentationsGL.CP E).1)
theorem harmonicDatum_swap_eq_self (i : (A0 E n).I) (g : GL (Fin (n + 1)) ℂ) : conjAtIndex (A0 E n) i g = g := by
  have : (A0 E n).φ i = AutomorphicRepresentationsGL.coE (wI (A0 E n) i) := by
    rw [show wI (A0 E n) i = i from harmonicDatum_placeMap_eq_self i]; rfl
  unfold conjAtIndex
  rw [if_pos this]
  rfl
theorem equiv_complexPlaceInclusion_eq_mulSingle (d : LatticeDatumChoices₃ E n) (i : (A0 E n).I) (h : GL (Fin (n + 1)) ℂ) :
    d.g.e (AutomorphicRepresentationsGL.jC i h) = (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i h, 1) := by
  classical
  refine Prod.ext (funext fun j => ?_) ?_
  · show (eI (A0 E n) 1 (AutomorphicRepresentationsGL.jC i h).1) j = _
    rw [archimedeanConjugation_apply, harmonicDatum_swap_eq_self, harmonicDatum_placeMap_eq_self, Pi.one_apply, inv_one, one_mul, mul_one]
    rfl
  · show (UnitaryTraceFormula.e0 E (n + 1)).symm (AutomorphicRepresentationsGL.jC i h).2 = 1
    exact map_one _
theorem e_mul (d : LatticeDatumChoices₃ E n) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (i : (A0 E n).I) (h : GL (Fin (n + 1)) ℂ) :
    d.g.e (x * AutomorphicRepresentationsGL.jC i h) = ((d.g.e x).1 * Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i h, (d.g.e x).2) := by
  have e := map_mul d.g.e x (AutomorphicRepresentationsGL.jC i h)
  rw [equiv_complexPlaceInclusion_eq_mulSingle] at e
  exact e.trans (Prod.ext rfl (mul_one _))
variable [LG (GiN E n)] [LG (GfN E n)] {δ : Type} [Fintype δ] [DecidableEq δ]
theorem lie_dRt (d : LatticeDatumChoices₃ E n) {c : Frm (GiN E n) (GfN E n) (ιN E n) δ} (hc : IsSmoothForm (SymmetricSpaceGL₂ E n) c) (i : (A0 E n).I)
    (Xm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Z : (SymmetricSpaceGL₂ E n).g)
    (hZ : ∀ t, (SymmetricSpaceGL₂ E n).ex Z t = Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i (AutomorphicRepresentationsGL.matrixExpGL Xm t)) (p) :
    AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) Xm (fun x => c (d.g.e x) p) = fun x => rightDerivative (SymmetricSpaceGL₂ E n) Z c (d.g.e x) p := by
  funext x
  have h := hasDerivAt_pi.1 ((hc (d.g.e x).2).hR Z (d.g.e x).1) p
  refine Eq.trans ?_ h.deriv
  unfold AutomorphicRepresentationsGL.lieDerivativeAlong
  congr 1
  funext t
  show c (d.g.e (x * _)) p = c (_ * (SymmetricSpaceGL₂ E n).ex Z t, _) p
  rw [e_mul, hZ]
theorem smooth_at_complexPlace_of_smooth (d : LatticeDatumChoices₃ E n) {c : Frm (GiN E n) (GfN E n) (ιN E n) δ} (hc : IsSmoothForm (SymmetricSpaceGL₂ E n) c) (p) (i : (A0 E n).I)
    (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => c (d.g.e (a * AutomorphicRepresentationsGL.jC i g)) p := by
  have hv := ((hc (d.g.e a).2).app p).shL (d.g.e a).1
  refine AutomorphicCohomology.SmoothRightDerivative.smG fun x0 => ?_
  obtain ⟨F, hF, hev⟩ := hv (Pi.mulSingle i x0)
  refine ⟨fun a => F (Function.update ((SymmetricSpaceGL₂ E n).r 1) i a), hF.comp (contDiff_update _ _ i), ?_⟩
  refine (((continuous_mulSingle (A := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i).tendsto x0).eventually hev).mono fun y hy => ?_
  have e : (SymmetricSpaceGL₂ E n).r (Pi.mulSingle i y) = Function.update ((SymmetricSpaceGL₂ E n).r 1) i y.val := by
    funext j; rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self]
      show (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) j y j).val = _
      rw [Pi.mulSingle_eq_same]
    · rw [Function.update_of_ne h]
      show (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i y j).val = _
      rw [Pi.mulSingle_eq_of_ne h]
      rfl
  exact (congrArg (fun z => c z p) (e_mul d a i y)).trans (hy.trans (congrArg F e))
end ArtinGaloisProofs.WignerCasimirEigenvalue
