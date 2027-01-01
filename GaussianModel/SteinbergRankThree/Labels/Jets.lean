import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy

noncomputable section

namespace SteinbergRankThree
open Half

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q]

variable (P) in
def Jet (n : ℕ) : Type := {d : Var P →₀ ℕ // d.degree < n}

instance (n) : Finite (Jet P n) := (Finsupp.finite_of_degree_lt n).to_subtype

instance (n) : Fintype (Jet P n) := .ofFinite _

instance (n) : DecidableEq (Jet P n) := Classical.decEq _

end SteinbergRankThree
