import Functoriality.Statements.Statements.LocalLanglands.LocalFields
open MeasureTheory Matrix LocalLanglandsLocalField.LF
noncomputable section
namespace LocalLanglandsLocalField
variable {x : LF} {n m k : ℕ}
instance (x : LF) (n : ℕ) : MeasurableSpace (GeneralLinearGroup.det : x.G n →* x.Kˣ).ker := borel _
end LocalLanglandsLocalField
end
