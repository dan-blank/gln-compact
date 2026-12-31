import AnabelianGeometry.ReciprocityLaw.Complements.Covers
import AnabelianGeometry.ReciprocityLaw.Complements.CuspCount
import AnabelianGeometry.ReciprocityLaw.Complements.WeilPairingDuality
import AnabelianGeometry.ReciprocityLaw.Complements.Genus
import AnabelianGeometry.ReciprocityLaw.Complements.GenusAsRank
import AnabelianGeometry.ReciprocityLaw.Complements.Jacobian
import AnabelianGeometry.ReciprocityLaw.Complements.Composition
import AnabelianGeometry.ReciprocityLaw.Complements.NonzeroLayer
import AnabelianGeometry.ReciprocityLaw.Complements.Uniqueness
import AnabelianGeometry.ReciprocityLaw.Jacobians.Unconditional
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Kummer


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Complements

theorem Complements.commonType : CommonType := by
  intro K _ _ X M C P G
  obtain ⟨g, hg⟩ := M.C.exists_hasGenus
  obtain ⟨G', -⟩ := (curvesOver K).generic C P M.C G
  exact ⟨g, _, M.hasType hg, (genus_eq P.curve G').trans (genus_of_hasGenus hg), encard_cusps P G⟩

theorem lawComplements : LawComplements :=
  lawComplements_of curvesOver commonType modelUnique coverExists modelOfCover
    (jacobianOfCurve_of SectionsAndComplements.Jac.Main.jacobianExists_holds curvesOver)
    (homologyIsTate_of SectionsAndComplements.Jac.Main.jacobianExists_holds curvesOver Reduction.kummer weilPairingExists)
    nonzeroLayer fun K _ _ ℓ _ => (SectionsAndComplements.Jac.faltingsHolds K ℓ).tate

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
