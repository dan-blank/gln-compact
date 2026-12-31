import ArtinConjecture.AllFields.GaloisPoints.FramedLifting.ObstructionAnnihilation
import ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Newton
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O]

theorem finite_of_tors {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] {a : ℕ}
    (h : ∀ x : M, p ^ a • x = 0) : Finite M := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := M)
  refine .of_surjective (fun c : Fin k → ZMod (p ^ a) => ∑ i, (c i).val • s i) fun x => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := x)))
  exact ⟨fun i => PadicInt.toZModPow a (c i), Finset.sum_congr rfl fun i _ => by rw [← pmul_eq h, pmul_eq_smul ⟨a, h⟩]⟩

abbrev red (s : O) : O →+* O ⧸ Ideal.span {s} := Ideal.Quotient.mk _

theorem red_eq_zero {s : O} {f : O[X]} : mapRingHom (red s) f = 0 ↔ Polynomial.C s ∣ f := by
  simp [C_dvd_iff_dvd_coeff, Polynomial.ext_iff, Ideal.Quotient.eq_zero_iff_dvd]

variable [IsDomain O] [IsDiscreteValuationRing O] {r : MatRep F.G (Fin (n + 1)) O} {S : F.Lev} (hr : r.IsRep O S.set)
include hr

variable [CharZero O]

end ArtinAllFields.Gal.Framed
