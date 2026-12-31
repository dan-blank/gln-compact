import AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.Charts
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix
def kr {k K : Type} [Field k] [Fintype K] {n n' : K → Type} (A : ∀ i, Matrix (n i) (n' i) k) : Matrix (∀ i, n i) (∀ i, n' i) k := fun x y => ∏ i, A i (x i) (y i)
def k2 {k n : Type} [Field k] (a : Matrix n n k) : Matrix (n × n) (n × n) k := fun p q => a p.1 q.1 * a p.2 q.2
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
end OuterAction₂
end G
end PadicSections
