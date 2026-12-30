import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.IntegralCoordinates.Defs
import AbcConjecture.NumberFields.FieldSide.Statements
import AbcConjecture.NumberFields.Effective.Correspondence.Constants
import AbcConjecture.NumberFields.Effective.Certificate.Defs

namespace AbcNumberFields.E
open UniformInequality

def B0 : ℕ → ℕ := calcF EffectiveCorrespondence.dictionaryUniformBound preF
def PlanDef1Certificate : Prop := CertificateWith Cert.s0 Cert.mOf Cert.kapOf

end AbcNumberFields.E
