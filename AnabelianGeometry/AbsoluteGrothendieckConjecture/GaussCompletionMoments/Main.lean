import AnabelianGeometry.AbsoluteGrothendieckConjecture.MomentsStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.RationalityCriterion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.DerivationExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentsPart02

noncomputable section

theorem partialsExtendToGalois_thm : partialsExtendToGalois := by
  intro K _ _ _ _ _ d HH _ _ _ _ j
  exact partialsExtendToGalois_var HH j

theorem momentsRationality_thm : momentsRationality := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' hD' Y _ u M hinj hu0 hne hM0 hperm hM hdu Γ _ x hx hAb
  have h : isMomentData K d HH D' u M x 0 :=
    ⟨hD', hinj, hu0, hne, hM0, hperm, hM, hdu, hx, hAb⟩
  exact ⟨fun m => exists_rationalFunction_eq_coeff_prod_linear_forms hK D' u M x h m, fun y j => gaussCompletionMoments_lemma3 hK D' u M x h y j,
    fun y => gaussCompletionMoments_lemma1 hK D' u M x h y⟩

end
