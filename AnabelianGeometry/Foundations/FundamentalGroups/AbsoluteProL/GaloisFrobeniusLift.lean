import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.DescentKummerStatements
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.RootsOfUnity
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

theorem absGalois_frob : FrobeniusLiftExists := by
  intro l ka K _ _ _ _ _ _ hF
  exact ksCycFrob l ka K (ksGalois l ka K) hF

end G
end PadicSections

end
