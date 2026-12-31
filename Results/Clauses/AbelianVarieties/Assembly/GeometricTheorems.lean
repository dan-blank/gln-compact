import Results.Clauses.AbelianVarieties.Statements.GeometricHypotheses
import Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Results.Clauses.AbelianVarieties.GroupSchemes.FrobeniusEndomorphism
import Results.Clauses.AbelianVarieties.GroupSchemes.Uniformisation
import Results.Clauses.AbelianVarieties.GroupSchemes.FiniteSubgroups
import Results.Clauses.AbelianVarieties.GroupSchemes.KernelAndImage
import Results.Clauses.AbelianVarieties.GroupSchemes.Polarisation
import Results.Clauses.AbelianVarieties.GroupSchemes.QuotientIsogenyRank
import Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel
import Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections
import Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm
import Results.Clauses.AbelianVarieties.WeilPairing.Pullback
import Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormFunctoriality
import Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormDeterminant
import Results.Clauses.AbelianVarieties.GroupSchemes.ParallelogramIdentity
import Results.Clauses.AbelianVarieties.WeilPairing.WeilBound


namespace MainClauses.AbelianCuspForms

theorem fromFermatFiles : FromFermatFiles where
  dimension := dimension
  fixer := morphismStabiliserFiniteIndex_holds
  count := count
  torsion_dense := torsion_dense
  kernel := kernel subgroup_law
  image := image
  injective_closed := injective_closed
  retraction_closed := retraction_closed
  dimension_lt := dimension_lt
  uniformisation := uniformisation
  rank_dvd := rank_dvd
  finite_subgroup := finite_subgroup count
  degree_form := degree_form
  frobenius_end := frobenius_end
  good_model := good_model base_hom
  torsion_rigid := torsion_rigid
  weil_bound := fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
    have hf : St_form_functor := form_functor pairing_pull form
    have hs : St_form_size := form_size theta_kernel h₉ h₁₀
    have hp : St_positivity := positivity h₁ hs hf riemann_roch pull_sections h0_mono theta_kernel h₂ count tensor_pow
    weil_bound (polarised frobenius_pull ample_fixed) (frobenius_traces hp (parallelogram tensor_pow) form hf hs h₃ h₄ h₂ h₅ count tensor_pow h₆) h₇ h₄ h₈ frobenius_end h₂ h₅
      count base_hom h₆

end MainClauses.AbelianCuspForms
