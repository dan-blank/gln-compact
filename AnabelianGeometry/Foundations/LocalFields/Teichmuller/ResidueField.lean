import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace OmExR

open Polynomial

variable (p : ℕ) [Fact p.Prime]

abbrev OO : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring

abbrev TeichmullerResidueField : Type := IsLocalRing.ResidueField (OO p)

theorem res_eq_zero (a : OO p) :
    IsLocalRing.residue (OO p) a = 0 ↔ ‖(a : PadicAlgCl p)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one,
    PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe]
  simp

theorem p_zero : ((p : ℕ) : TeichmullerResidueField p) = 0 := by
  rw [← map_natCast (IsLocalRing.residue (OO p)), res_eq_zero]
  have h1 := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
  rw [PadicAlgCl.valuation_p] at h1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  rw [← h1]
  push_cast
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ hp

instance charP : CharP (TeichmullerResidueField p) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (p_zero p)

end OmExR
end G
end PadicSections
