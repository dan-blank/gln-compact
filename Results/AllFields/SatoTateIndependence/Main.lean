import Results.AllFields.SatoTateIndependence.EqualCharacters
import Results.AllFields.SatoTateIndependence.ImagesOverGalois
import Results.AllFields.SatoTateIndependence.RigidImages
import Results.AllFields.SatoTateIndependence.GroupsAgree
import Results.AllFields.SatoTateIndependence.PairOfSystems
import Results.AllFields.SatoTateIndependence.ClassFieldTheory
import Results.AllFields.SatoTateIndependence.Assembly


namespace SectionsAndComplements.Close.Gr
open Two

theorem twoGroups (F : Type) [Field F] [NumberField F] : TwoGroups F :=
  twoGroups_of s_generic s_system langlands_group_with_class_field_theory (s_rigid (s_same s_alike) s_line) (s_agree s_generic s_system s_alike (s_same s_alike)) F

end SectionsAndComplements.Close.Gr
