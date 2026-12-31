import GaussianModel.RationalPoints.Construction.Fourier.Translates

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module
open Pic (Mor quad pair form)
variable {k : Type} [Field k] [Ground k] {ξ : LineBundle (M k)} {n q K : ℕ}

@[simp] theorem deg_twist (u : M k) : (twist n u).deg = 0 := (congrArg Pic.deg (cls_poincare Mor.id (Mor.const u))).trans (by simp)

variable (k n) in
def grid : torsion k n ↪ M k := .subtype _

variable [CharZero k] [NeZero n]

theorem finrank_torsion (pos : 0 < ξ.deg) (l : ξ.deg < n ^ 2) : finrank k (composed ((↑) : torsion k n → M k) ξ.sec) = ξ.deg :=
  have := Fintype.ofFinite (torsion k n); finrank_values (grid k n) pos (by rw [Fintype.card_eq_nat_card, card_torsion]; exact_mod_cast l)

theorem finrank_transform (pos : 0 < ξ.deg) (l : ξ.deg < n ^ 2) (u) : finrank k (transform ξ n u) = ξ.deg :=
  (finrank_torsion (by simpa) (by simpa)).trans (by simp)

end GaussianFoundations.Points.Construction.Fourier
