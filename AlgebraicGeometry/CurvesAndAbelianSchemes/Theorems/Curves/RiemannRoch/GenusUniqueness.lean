import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.RiemannIndexOfCurve
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Repartitions.IndexOfSpecialtyCohomology
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.IndexOfSpecialtyVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.StichtenothGenusExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.NegativeDegreeVanishing
namespace FermatProofs.RiemannRochGenusUniqueness


universe u v

open AlgebraicCurve

theorem solution
    {K : Type u} {F : Type v} [Field K] [PerfectField K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (hC : ConstantsAreBase K F)
    {Kc : Divisor K F} {g : ℕ}
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    g = functionFieldGenus K F := by
  obtain ⟨γ, hγ⟩ := exists_genus_riemannIndex_of_isCurveOver (K := K) (F := F) hC

  have star : ∀ D : Divisor K F, (indexOfSpecialty D : ℤ) = γ - g + ell (Kc - D) := by
    intro D
    have h1 := (hγ D).2
    have h2 := hRR D
    linarith
  obtain ⟨⟨Q⟩, hfin, γ₀, D₀, hreach⟩ := stichtenothGenusExists_of_isCurveOver (K := K) (F := F) hC
  have : Nonempty (Place K F) := ⟨Q⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := hfin

  obtain ⟨n, hn⟩ := exists_indexOfSpecialty_nsmul_single_eq_zero_of_genusReached hreach Q
  have hle : γ ≤ g := by
    have h := star ((n : ℤ) • Finsupp.single Q 1)
    rw [hn] at h
    have h' : (0 : ℤ) ≤ ell (Kc - (n : ℤ) • Finsupp.single Q 1) := Int.natCast_nonneg _
    push_cast at h
    linarith

  have : Module.Finite K Q.ResidueField := IsCurveOver.finiteResidue Q
  have hdeg : 0 < (Q.deg : ℤ) := by
    have : 0 < Module.finrank K Q.ResidueField := Module.finrank_pos
    exact_mod_cast this
  have hvan : ell (Kc - (Kc + Finsupp.single Q 1)) = 0 := by
    apply ell_eq_zero_of_degree_neg
    rw [sub_add_cancel_left, map_neg, Divisor.degree_single]
    linarith
  have hge : (g : ℤ) ≤ γ := by
    have h := star (Kc + Finsupp.single Q 1)
    rw [hvan] at h
    have h' : (0 : ℤ) ≤ indexOfSpecialty (Kc + Finsupp.single Q 1) := Int.natCast_nonneg _
    push_cast at h
    linarith
  have hγg : γ = g := le_antisymm hle hge

  have hi0 : (indexOfSpecialty (0 : Divisor K F) : ℤ) = γ := by
    have h := (hγ 0).2
    rw [ell_zero_eq_one_of_constantsAreBase hC, map_zero] at h
    push_cast at h
    linarith
  have hH1 : indexOfSpecialty (0 : Divisor K F) = functionFieldGenus K F :=
    indexOfSpecialty_eq_finrank_H1 (0 : Divisor K F)
  have : (g : ℤ) = functionFieldGenus K F := by rw [← hH1, hi0, hγg]
  exact_mod_cast this
end RiemannRochGenusUniqueness
end FermatProofs
section

universe u v

open AlgebraicCurve
theorem AlgebraicCurve.eq_functionFieldGenus_of_forall_ell_sub_ell_eq
    {K : Type u} {F : Type v} [Field K] [PerfectField K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (hC : ConstantsAreBase K F)
    {Kc : Divisor K F} {g : ℕ}
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    g = functionFieldGenus K F := by p2m_exact_reverting @_root_.FermatProofs.RiemannRochGenusUniqueness.solution
end
