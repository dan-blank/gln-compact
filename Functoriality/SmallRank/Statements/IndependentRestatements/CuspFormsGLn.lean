import Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology RamanujanSelberg
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace CuspFormTheorems
variable {F : Type} [Field F] [NumberField F]

def Same (f g : Form F) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ a

end CuspFormTheorems
