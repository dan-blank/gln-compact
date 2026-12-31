import AbelianVarieties.MumfordTate.TateForms.Statements.PuncturedPlane.Statement

open Matrix Topology Filter Complex
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ}

open Classical in
def tay (F : UniversalCover₂ x → ℂ) : PowerSeries ℂ :=
  if h : Hol F then .mk fun j => iteratedDeriv j (h (o x)).choose x.1 / j.factorial else 0
def toeplitzJetMatrix {F R : Type} [CommRing R] (m : ℕ) (A : Matrix F F (PowerSeries R)) : Matrix (F × Fin m) (F × Fin m) R :=
  fun p q => if q.2 ≤ p.2 then PowerSeries.coeff (p.2 - q.2 : ℕ) (A p.1 q.1) else 0
end MumfordTateTateForms.Q
