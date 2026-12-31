import ForMathlib.NumberTheory.HeckeLFunction.FunctionalEquation
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Calculus.DSlope
import ForMathlib.BasicLemmas
import ForMathlib.NumberTheory.HeckeCharacters.Defs
import ForMathlib.Analysis.Complex.ExpLowerBound
import ForMathlib.NumberTheory.RayClassFields.Ideals
import ForMathlib.NumberTheory.ClassFieldTheory.Existence.ExistenceTheorem
import ForMathlib.NumberTheory.ClassFieldTheory.Reciprocity.ArtinReciprocity
import ForMathlib.NumberTheory.HeckeLFunction.EulerProduct
import ForMathlib.NumberTheory.ZeroFreeRegion.Basic
import ForMathlib.LogDerivLemmas
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import ForMathlib.NumberTheory.Nagell.Tent.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ForMathlib.Compatibility.Lemmas
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import ForMathlib.NumberTheory.HeckeCharacters.InfinityChar
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic

open NumberField ClassFieldTheory AlgebraicNumberTheory HeckeCharacter HeckeLFunction Filter
open scoped Topology

namespace Science.RayClassFields

variable {K : Type} [Field K] [NumberField K]

theorem exists_isRayClassField {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H) (_ : IsAbelianGalois K H),
      IsRayClassField m H := by
  obtain ⟨H, _, _, _, _, hu, -, hk, -⟩ :=
    existence_theorem K m (rayIdeals m) hm le_rfl (rayIdeals_le_coprimeIdeals m)
  exact ⟨H, _, _, _, _, hu, hk⟩

section Fields

variable {E F : Type} [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
  [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]

theorem IsRayClassField.artinSymbol_eq_iff {m I J : Ideal (𝓞 K)} (h : IsRayClassField m F)
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hI' : IsCoprime I m) (hJ' : IsCoprime J m) :
    artinSymbol F I = artinSymbol F J ↔ (ofIdeal I)⁻¹ * ofIdeal J ∈ rayIdeals m := by
  have hc : (ofIdeal I)⁻¹ * ofIdeal J ∈ coprimeIdeals m :=
    mul_mem (inv_mem ((ofIdeal_mem_coprimeIdeals_iff hI).2 hI')) ((ofIdeal_mem_coprimeIdeals_iff hJ).2 hJ')
  rw [← h.ker, Subgroup.mem_inf, and_iff_left hc, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  rfl

theorem nonempty_algHom_of_ker_le {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hE : UnramifiedOutside E m)
    (hF : UnramifiedOutside F m) (h : (artinMap F).ker ⊓ coprimeIdeals m ≤ (artinMap E).ker) :
    Nonempty (E →ₐ[K] F) := by
  obtain ⟨M, _, _, _, _, _, _, _, _⟩ := exists_isGalois_over (K := K) (L := F) (E := E)
  let jE : E →ₐ[K] M := IsScalarTower.toAlgHom K E M
  let jF : F →ₐ[K] M := IsScalarTower.toAlgHom K F M
  have hfix : ∀ σ : Gal(M/K), (∀ y : F, σ (jF y) = jF y) → ∀ x : E, σ (jE x) = jE x := by
    intro σ hσ x
    obtain ⟨v, -, hv, hvm⟩ := exists_isFrobeniusAbove_of_eventually σ
      (eventually_cofinite_not_asIdeal_dvd m hm)
    have h1 : σ.restrictNormal F = 1 := AlgEquiv.ext fun y =>
      (algebraMap F M).injective ((σ.restrictNormal_commutes F y).trans (hσ y))
    have h2 := (isFrobeniusAbove_iff_frobeniusElement_eq v (hF v hvm) _).1 (hv.restrictNormal (L := F))
    have h3 := (isFrobeniusAbove_iff_frobeniusElement_eq v (hE v hvm) _).1 (hv.restrictNormal (L := E))
    have h4 : artinMap E (ofPrime v) = 1 :=
      h ⟨(artinMap_ofPrime v).trans (h2.trans h1), ofPrime_mem_coprimeIdeals m v hvm⟩
    rw [artinMap_ofPrime, h3] at h4
    have h5 := σ.restrictNormal_commutes E x
    rw [h4] at h5
    exact h5.symm
  have hle : ∀ x : E, jE x ∈ jF.fieldRange := fun x => by
    rw [← IsGalois.fixedField_fixingSubgroup jF.fieldRange, IntermediateField.mem_fixedField_iff]
    exact fun σ hσ => hfix σ (fun y => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ⟨y, rfl⟩) x
  exact ⟨(AlgEquiv.ofInjectiveField jF).symm.toAlgHom.comp (jE.codRestrict jF.range hle)⟩

theorem IsRayClassField.nonempty_algHom {m m' : Ideal (𝓞 K)} (hE : IsRayClassField m' E)
    (hF : IsRayClassField m F) (hm : m ≠ ⊥) (h : m ≤ m') : Nonempty (E →ₐ[K] F) := by
  have hd : m' ∣ m := Ideal.dvd_iff_le.2 h
  refine nonempty_algHom_of_ker_le hm (fun v hv => hE.unramified v fun h' => hv (h'.trans hd))
    hF.unramified ?_
  rw [hF.ker]
  exact (rayIdeals_anti _ _ hd).trans hE.rayIdeals_le_ker

end Fields

variable {H : Type} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]

end Science.RayClassFields
