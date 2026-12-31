import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace Kal
variable (l : ℕ) [Fact l.Prime]
abbrev Kb : Type := PadicAlgCl l
variable {l} {T T' : Type} [AddCommGroup T] [AddCommGroup T']
end Kal
end G
end PadicSections
