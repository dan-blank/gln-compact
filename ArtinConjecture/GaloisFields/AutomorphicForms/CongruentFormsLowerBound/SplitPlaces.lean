import ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ConjugatePlace
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.B3low
open ArtinGaloisProofs.InducedHodgeTateWeightStep (trans_F gal_iff gal_sup mem_gal_sqrtField_iff₃ sq_sq cc_inv cc_pos cc_neg)

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem dec_of_same {F : Fld} [FiniteDimensional ℚ F] {Q : Ideal Zb} [Q.IsPrime] {c : AbsGaloisRat}
    (hs : LieOverSamePlace F (c • Q) Q) : ∃ h ∈ Gal F, h * c ∈ DecompositionGroupAt Q := by
  obtain ⟨h, hh, e⟩ := trans_F F (c • Q) Q hs
  refine ⟨h, hh, ?_⟩
  show (h * c) • Q = Q
  rw [mul_smul]; exact e.symm

section places
variable {K : Fld} [NumberField K]

theorem cc_coe [IsCMField K] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (x : K) :
    ((IsCMField.complexConj K x : K) : Qb) = c (x : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  let ψ : K →+* ℂ := φ.comp (algebraMap K Qb)
  have h1 := IsCMField.complexEmbedding_complexConj (K := K) ψ x
  apply φ.injective
  rw [hφ]
  exact h1

theorem conj_under [IsCMField K] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {w w' : RamanujanSelberg.Pl K} (h : UnitaryTraceFormula.IsConjugatePlace w w') {Q : Ideal Zb}
    (hQ : Q.under (𝓞 K) = w.asIdeal) : (c • Q).under (𝓞 K) = w'.asIdeal := by
  ext y
  rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, cc_inv hc]
  let x := IsCMField.ringOfIntegersComplexConj K y
  have hx : c • algebraMap (𝓞 K) Zb y = algebraMap (𝓞 K) Zb x := by
    apply RingOfIntegers.ext
    show c ((y : K) : Qb) = ((IsCMField.complexConj K (y : K) : K) : Qb)
    rw [cc_coe hc]
  rw [hx, ← Ideal.mem_comap, ← Ideal.under_def, hQ]
  apply h x y
  show (y : K) = IsCMField.complexConj K (IsCMField.complexConj K (y : K))
  rw [IsCMField.complexConj_apply_apply]

end places

end ArtinGaloisProofs.B3low
