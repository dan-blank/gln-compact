import GaussianModel.MaassForms.Descent.SystemsAndFrames.Main
import GaussianModel.MaassForms.Descent.Counting.Main
import GaussianModel.MaassForms.Descent.Ideals.Main
import GaussianModel.MaassForms.Descent.Conclusion.FieldChange
import GaussianModel.MaassForms.Descent.Conclusion.BasePoint
import GaussianModel.MaassForms.Descent.Conclusion.ScaleOne
import GaussianModel.MaassForms.Descent.Separation.AsymptoticPoints
import GaussianModel.MaassForms.Descent.Separation.FixedPoints
import GaussianModel.MaassForms.Descent.TameElements.Oscillation
import GaussianModel.MaassForms.Descent.Conclusion.Theorem
import GaussianModel.MaassForms.Descent.Limit.Main
import GaussianModel.MaassForms.Descent.CompleteSystems.Main
import GaussianModel.MaassForms.Descent.TameElements.Main

namespace Maass.Descent

instance : TameElements := ⟨exists_tame⟩

instance : Theorem := theorem_of_pieces

end Maass.Descent
