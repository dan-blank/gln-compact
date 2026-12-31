import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace AlgebraicResidueField

universe u

variable {Om : Type u} [Field Om] [CharZero Om] (O : ValuationSubring Om)
  (h1 : ∀ c : Om, IsAlgebraic ℚ c → c ∈ O)
  (h2 : ∀ z ∈ O, ∃ c : Om, IsAlgebraic ℚ c ∧ O.valuation (z - c) < 1)

def ι : algebraicClosure ℚ Om →+* O :=
  (algebraMap (algebraicClosure ℚ Om) Om).codRestrict O
    (fun c => h1 _ (mem_algebraicClosure_iff.1 c.2))

theorem coe_ι (c : algebraicClosure ℚ Om) : ((ι O h1 c : O) : Om) = c := rfl

def ψ : algebraicClosure ℚ Om →+* IsLocalRing.ResidueField O :=
  (IsLocalRing.residue O).comp (ι O h1)

include h2 in
theorem ψ_surj : Function.Surjective (ψ O h1) := by
  intro r
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨c, hc, hv⟩ := h2 z z.2
  refine ⟨⟨c, mem_algebraicClosure_iff.2 hc⟩, ?_⟩
  show IsLocalRing.residue O (ι O h1 _) = _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hm : z - ι O h1 ⟨c, mem_algebraicClosure_iff.2 hc⟩ ∈ IsLocalRing.maximalIdeal O := by
    rw [O.valuation_lt_one_iff]
    simpa [coe_ι] using hv
  simpa using (IsLocalRing.maximalIdeal O).neg_mem_iff.2 hm

def e : algebraicClosure ℚ Om ≃+* IsLocalRing.ResidueField O :=
  RingEquiv.ofBijective (ψ O h1) ⟨(ψ O h1).injective, ψ_surj O h1 h2⟩

def j : IsLocalRing.ResidueField O →+* Om :=
  (algebraMap (algebraicClosure ℚ Om) Om).comp (e O h1 h2).symm.toRingHom

theorem res_comp_ι : (IsLocalRing.residue O).comp (ι O h1) = (e O h1 h2).toRingHom := rfl

end AlgebraicResidueField
end K
end PadicSections

end
