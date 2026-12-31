import GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Variety
open Function TensorProduct

private theorem exists_field {R A B : Type} [Field R] [Field A] [Field B] (α : R →+* A) (β : R →+* B) :
    ∃ (E : Type) (_ : Field E) (u : A →+* E) (v : B →+* E), ∀ r, u (α r) = v (β r) := by
  algebraize [α, β]
  obtain ⟨m, _⟩ := Ideal.exists_maximal (A ⊗[R] B)
  exact ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp (algebraMap _ _), (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom,
    fun r => congrArg (Ideal.Quotient.mk m) (Algebra.TensorProduct.includeRight.commutes r).symm⟩

theorem exists_amalgam {R A B : Type} [CommRing R] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (α : R →+* A) (β : R →+* B)
    (h : ∀ r, α r = 0 ↔ β r = 0) : ∃ (E : Type) (_ : Field E) (u : A →+* E) (v : B →+* E), Injective u ∧ Injective v ∧ ∀ r, u (α r) = v (β r) := by
  have := RingHom.ker_isPrime α
  obtain ⟨E, _, u, v, e⟩ := exists_field
    (Ideal.ResidueField.lift (RingHom.ker α) ((algebraMap _ (FractionRing A)).comp α) (fun _ => by simp) fun _ => by simp [IsUnit.mem_submonoid_iff])
    (Ideal.ResidueField.lift (RingHom.ker α) ((algebraMap _ (FractionRing B)).comp β) (fun _ => by simp [h]) fun _ => by simp [IsUnit.mem_submonoid_iff, h])
  exact ⟨E, _, u.comp (algebraMap _ _), v.comp (algebraMap _ _), u.injective.comp (IsFractionRing.injective ..),
    v.injective.comp (IsFractionRing.injective ..), fun r => by simpa using e (algebraMap _ _ r)⟩

variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''}

end RamanujanBound.Variety
