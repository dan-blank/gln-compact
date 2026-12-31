import GaussianModel.Foundations.Laurent.ClassicalSeries.Substitution

noncomputable section
namespace GaussianFoundations.Laurent.Schreier
open Polynomial Filter
open scoped LaurentSeries PowerSeries
open Subst (var)
variable {A B k : Type*} [CommRing A] [CommRing B] [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP A p] [CharP B p] [CharP k p] {n : ℕ}

instance instCharPLaurentSeries : CharP k⸨X⸩ p := (HahnSeries.C.charP_iff_charP p).1 ‹CharP k p›

variable [IsSepClosed k] {P : k[X]}

end GaussianFoundations.Laurent.Schreier
