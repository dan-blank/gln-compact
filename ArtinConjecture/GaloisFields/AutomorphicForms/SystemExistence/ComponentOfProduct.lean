import ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.ProductOverPlaces
import ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.DeepAndFixedPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem lenAt_ge_one (μ : (places k).P →₀ ℕ) (v : (places k).V) : (1 : ℝ) ≤ lenAt μ v := by
  unfold lenAt
  have : 1 ≤ ∏ p ∈ μ.support.filter (fun p => ArtinGalois.AW.Places.pl p = v), ArtinGalois.AW.Places.nm p ^ μ p := by
    apply Finset.one_le_prod'
    intro p _
    apply Nat.one_le_pow
    unfold ArtinGalois.AW.Places.nm
    apply Nat.pow_pos
    show 0 < Ideal.absNorm (ArtinGalois.AW.Places.pl p).1.asIdeal
    exact Nat.pos_of_ne_zero (fun h => (ArtinGalois.AW.Places.pl p).1.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  exact_mod_cast this

theorem cpt_prod_above {N : ℕ} (l : List (places k).V) (hl : l.Nodup) (tp : (places k).V → RamanujanSelberg.G k N)
    (htp : ∀ v w, w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v → cpt w (tp v) = 1) (v : (places k).V) (w : RamanujanSelberg.Pl k) (hw : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) :
    cpt w (l.map tp).prod = if v ∈ l then cpt w (tp v) else 1 := by
  rw [map_list_prod, List.map_map]
  exact prod_single l hl (cpt w ∘ tp) v (fun v' _ hv' => htp v' w (fun h' => hv' (above_unique h' hw)))

theorem isDiag_prod {N : ℕ} (l : List (RamanujanSelberg.G k N)) (h : ∀ x ∈ l, x.val.IsDiag) : l.prod.val.IsDiag := by
  induction l with
  | nil => exact Matrix.isDiag_one
  | cons x l ih =>
    rw [List.prod_cons, Units.val_mul]
    have hx := h x (List.mem_cons_self ..)
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Matrix.isDiag_iff_diagonal_diag] at hx hl
    rw [← hx, ← hl, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _

end ArtinGaloisProofs.TestSystemExistence
