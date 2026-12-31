import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Statement
import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Rational
import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Signs
import Reciprocity.FontaineMazur.Automorphy.CMFields.Induction
import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Angles

open NumberField Filter
open scoped Classical

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F}

private noncomputable def signOf : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom traceOfJ)

private theorem signOf_apply (R) : signOf R = (R.map traceOfJ).sum := rfl

private theorem signOf_weilInductionComplexReal (R) : signOf (AutomorphicRepresentationsGL.weilInductionComplexReal R) = 0 := by
  have zero (k t x) : ((SymmetricPowerDeduction.RI.D k t).map fun c => traceOfJ (c, x)).sum = 0 := by unfold SymmetricPowerDeduction.RI.D; split_ifs <;> simp [traceOfJ]
  simp [signOf_apply, AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.map_bind, zero]

private theorem signOf_twist (R : Multiset (SymmetricPowerDeduction.RI × ℝ)) : signOf (R.map signTwist) = -signOf R := by
  have neg : ∀ a, traceOfJ (signTwist a) = -traceOfJ a := by rintro ⟨⟨_ | _, _⟩ | _, _⟩ <;> simp [signTwist, traceOfJ]
  simp [signOf_apply, neg]

private noncomputable def realPlaces : (F →+* ℝ) ≃ AutomorphicRepresentationsGL.RP F :=
  .trans ⟨fun φ => ⟨Complex.ofRealHom.comp φ, RingHom.ext fun x => Complex.conj_ofReal (φ x)⟩, fun e => e.2.embedding, fun _ => rfl,
    fun e => Subtype.ext (RingHom.ext e.2.coe_embedding_apply)⟩ InfinitePlace.mkReal

private theorem realPlaces_val (φ : F →+* ℝ) : (realPlaces φ).1 = .mk (Complex.ofRealHom.comp φ) := rfl

variable [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves]

end FontaineMazurTheory.Automorphy.CMFields
