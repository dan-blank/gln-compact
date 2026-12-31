import Results.AllFields.Rationality.Steps
import Results.AllFields.Rationality.IsotypicProjectors


namespace SectionsAndComplements.Close.RationalityOfParameters

theorem coefficient : St_coefficient := fun _ _ _ _ _ _ _ _ good => GhProjector.main (fun v => GhProjector.sphericalLine (good v)) good

end SectionsAndComplements.Close.RationalityOfParameters
