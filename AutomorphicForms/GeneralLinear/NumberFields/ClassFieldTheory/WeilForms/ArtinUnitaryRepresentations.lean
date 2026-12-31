import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius

open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

namespace WeilUnitaryRepresentations
theorem under {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] (Q : Pl N) (v : Pl K)
    (h : ∀ x, algebraMap (𝓞 K) (𝓞 N) x ∈ Q.asIdeal ↔ x ∈ v.asIdeal) : Q.under (𝓞 K) = v := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext h)
end WeilUnitaryRepresentations

end GeneralLinearForms.WeilForms
