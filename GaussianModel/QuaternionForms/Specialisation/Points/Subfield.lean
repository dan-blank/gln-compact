import GaussianModel.QuaternionForms.Specialisation.Points.ValueFieldFactor
import GaussianModel.QuaternionForms.Specialisation.Subfield.Main

namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent Function Set

variable {L : Type} [CField L]

theorem ConstSubfield.isOpSubfield (K : ConstSubfield L) : IsOpSubfield (K : Set L) := K.range_incl ▸ .range K.incl

end QuaternionForms
