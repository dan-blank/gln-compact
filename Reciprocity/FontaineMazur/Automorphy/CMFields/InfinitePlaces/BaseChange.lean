import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Angles
import Reciprocity.FontaineMazur.Automorphy.CMFields.Induction
import Reciprocity.FontaineMazur.Automorphy.CMFields.Systems
import Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Pure
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

open IntermediateField Polynomial in
theorem exists_cm_above {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] (F : IntermediateField ℚ L) [NumberField F] [IsTotallyReal F] :
    ∃ (E : IntermediateField ℚ L) (_ : NumberField E), IsCMField E ∧ F ≤ E := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) two_pos
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have real {K : Type} [Field K] {φ : K →+* ℂ} (h : ComplexEmbedding.IsReal φ) (x : K) : x ^ 2 ≠ -1 := fun e =>
    (sq_nonneg (h.embedding x)).not_gt (by simp [← map_pow, e])
  have min := minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two (real (IsTotallyReal.complexEmbedding_isReal φ)))
    (x := i) (by simp [hi]) (monic_X_pow_sub_C _ two_ne_zero)
  have integral : _root_.IsIntegral F i := .of_pow two_pos (hi ▸ isIntegral_one.neg)
  have := adjoin.finiteDimensional integral
  have := Module.Free.of_divisionRing F F⟮i⟯
  have : Algebra.IsQuadraticExtension F F⟮i⟯ := ⟨by rw [adjoin.finrank integral, ← min, natDegree_X_pow_sub_C]⟩
  have field : NumberField F⟮i⟯ := .of_module_finite F _
  have : IsTotallyComplex F⟮i⟯ := ⟨fun v => InfinitePlace.isComplex_iff.2 fun h => real h (AdjoinSimple.gen F i) (Subtype.ext hi)⟩
  exact ⟨F⟮i⟯.toSubfield.toIntermediateField fun q => F⟮i⟯.algebraMap_mem ⟨_, F.algebraMap_mem q⟩, field,
    IsCMField.ofCMExtension F F⟮i⟯, fun x hx => F⟮i⟯.algebraMap_mem ⟨x, hx⟩⟩

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}

def AreAttached (σ : PadicAlgCl ℓ →+* ℂ) (w : ℕ) (τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ) (π : Fin n → AutomorphicRepresentationsGL.UC F) : Prop :=
  ∃ Z : Fin n → Completion.System F, Matches σ w τ (fun v => ∑ i, Z i v) ∧ ∀ i, ∀ᶠ v in cofinite, Equations.HasSatake v (π i).1.2 (Z i v)

theorem map_finset_sum {ι α β : Type} [Fintype ι] (f : α → β) (s : ι → Multiset α) : (∑ i, s i).map f = ∑ i, (s i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) ..

variable [Correspondence]

end FontaineMazurTheory.Automorphy.CMFields
