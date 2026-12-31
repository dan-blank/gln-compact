import GaussianModel.FiniteCovers.CuspForms.AllPrimes.Compare
import GaussianModel.FiniteCovers.CuspForms.AllPrimes.Irreducible

namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField IsDedekindDomain Statement Filter
open RankTwoForms.Statement (Eigenform)
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {v : HeightOneSpectrum (𝓞 F)}

section
variable {r : GaloisGroup F →ₜ* GL (Fin 2) ℂ} (finite : (Set.range r).Finite) (large : ∀ᶠ v in cofinite, HasPolynomial r v (polynomial (satake f) 0 v))
include finite large

omit finite large in
theorem fits_factor {K : FiniteGaloisIntermediateField F (AlgebraicClosure F)} {ρ : Gal(K/F) →* GL (Fin 2) ℂ}
    (e : ρ.comp (AlgEquiv.restrictNormalHom K) = r.toMonoidHom) : Fits f ρ v ↔ HasPolynomial r v (polynomial (satake f) 0 v) :=
  (fits_comp K.1 ρ).symm.trans (e ▸ fits_iff r.toMonoidHom)

theorem every_prime (out : ¬v.asIdeal ∣ f.level) : HasPolynomial r v (polynomial (satake f) 0 v) := by
  have : Finite r.toMonoidHom.range := finite
  have p := Nat.card_pos (α := r.toMonoidHom.range)
  obtain ⟨m, eq⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow (mul_pos two_pos p).ne' (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).one_lt)
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (m + 1)
  obtain ⟨K, ρ, mem, e⟩ := exists_factor r finite ζ
  have := NumberField.of_module_finite F K
  exact (fits_factor e).1 (fits_of_root (ζ := ⟨ζ, mem⟩) (large.mono fun _ => (fits_factor e).2) out p
    ((AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)).forall.2 fun σ =>
      congrArg Subtype.val (pow_card_eq_one' (G := r.toMonoidHom.range) (x := ⟨_, σ, congr($e.symm σ)⟩)))
    (.of_map_of_injective (f := K.1.val) z Subtype.val_injective) eq)

theorem isIrreducible : Statement.IsIrreducible r := by
  obtain ⟨K, ρ, -, e⟩ := exists_factor r finite 0
  have := NumberField.of_module_finite F K
  refine fun V h => irreducible (large.mono fun _ => (fits_factor e).2) V ((AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)).forall.2 fun σ => ?_)
  rw [← MonoidHom.comp_apply, e]; exact h σ

end

theorem artinAtEveryPrime (h : ArtinRepresentations) : ArtinAtEveryPrime := fun F _ _ f a =>
  (h F f a).imp fun _ ⟨finite, large⟩ => ⟨finite, isIrreducible finite large, fun _ => every_prime finite large⟩

end FiniteCoverTheory.Forms.AllPrimesCuspForms
