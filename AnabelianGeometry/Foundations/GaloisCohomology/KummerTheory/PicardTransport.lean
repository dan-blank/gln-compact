import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldTransport

open B

variable {k1 k2 F : Type} [Field k1] [Field k2] [Field F] [Algebra k1 F] [Algebra k2 F]

def plE (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a) :
    HPlace k1 F ≃ HPlace k2 F where
  toFun V := ⟨V.1, fun c => by rw [← ψ.apply_symm_apply c, hψ]; exact V.2.1 _, V.2.2⟩
  invFun V := ⟨V.1, fun c => by rw [← hψ]; exact V.2.1 _, V.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)

def divisorTransportEquiv₂ : HDiv k1 F ≃+ HDiv k2 F := Finsupp.domCongr (plE ψ hψ)

theorem divisorTransportEquiv_apply (D : HDiv k1 F) (V : HPlace k2 F) :
    divisorTransportEquiv₂ ψ hψ D V = D ((plE ψ hψ).symm V) := by
  simp [divisorTransportEquiv₂, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

theorem isDivOf_iff (f : F) (D : HDiv k1 F) :
    IsDivOf k2 F f (divisorTransportEquiv₂ ψ hψ D) ↔ IsDivOf k1 F f D := by
  constructor
  · intro h V t ht
    have := h (plE ψ hψ V) t ht
    rwa [divisorTransportEquiv_apply, Equiv.symm_apply_apply] at this
  · intro h V t ht
    rw [divisorTransportEquiv_apply]
    exact h ((plE ψ hψ).symm V) t ht

end ConstantFieldTransport
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantFieldTransport
open B
variable {k1 k2 F : Type} [Field k1] [Field k2] [Field F] [Algebra k1 F] [Algebra k2 F]
variable (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)

include hψ in
theorem hψs : ∀ a, algebraMap k1 F (ψ.symm a) = algebraMap k2 F a := fun a => by
  rw [← hψ, RingEquiv.apply_symm_apply]

include hψ in
theorem keeps (σ : F ≃+* F) (h : KeepsK (K := k1) σ) : KeepsK (K := k2) σ := by
  intro c
  obtain ⟨c', hc'⟩ := h (ψ.symm c)
  refine ⟨ψ c', ?_⟩
  rw [hψ, ← hc', hψs ψ hψ]

end ConstantFieldTransport
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantFieldTransport
open B
variable {k1 k2 F : Type} [Field k1] [Field k2] [Field F] [Algebra k1 F] [Algebra k2 F]

theorem range_eq (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a) :
    Set.range (algebraMap k1 F) = Set.range (algebraMap k2 F) := by
  ext x; constructor
  · rintro ⟨a, rfl⟩; exact ⟨ψ a, hψ a⟩
  · rintro ⟨a, rfl⟩; exact ⟨ψ.symm a, hψs ψ hψ a⟩

theorem mem_adjoin_iff (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)
    (S : Set F) (x : F) :
    x ∈ IntermediateField.adjoin k1 S ↔ x ∈ IntermediateField.adjoin k2 S := by
  rw [← IntermediateField.mem_toSubfield, ← IntermediateField.mem_toSubfield,
    IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, range_eq ψ hψ]

theorem isAlgebraic_iff (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)
    (x : F) : IsAlgebraic k1 x ↔ IsAlgebraic k2 x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    refine ⟨p.map (ψ : k1 →+* k2), (Polynomial.map_ne_zero_iff ψ.injective).2 hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap k2 F).comp (ψ : k1 →+* k2) = algebraMap k1 F := by
      ext a; exact hψ a
    rw [this, ← Polynomial.aeval_def, hx]
  · rintro ⟨p, hp, hx⟩
    refine ⟨p.map (ψ.symm : k2 →+* k1), (Polynomial.map_ne_zero_iff ψ.symm.injective).2 hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap k1 F).comp (ψ.symm : k2 →+* k1) = algebraMap k2 F := by
      ext a; exact hψs ψ hψ a
    rw [this, ← Polynomial.aeval_def, hx]

theorem isAlgebraic_sub {E1 : IntermediateField k1 F} {E2 : IntermediateField k2 F}
    (h : ∀ x, x ∈ E1 ↔ x ∈ E2) (a : F) (ha : IsAlgebraic E1 a) : IsAlgebraic E2 a := by
  obtain ⟨p, hp, hx⟩ := ha
  let f : E1 →+* E2 :=
    { toFun := fun e => ⟨e, (h e).1 e.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hx

theorem isFunField (ψ : k1 ≃+* k2) (hψ : ∀ a, algebraMap k2 F (ψ a) = algebraMap k1 F a)
    (hF : IsFunField k1 F) : IsFunField k2 F := by
  obtain ⟨⟨S, hS⟩, ⟨x, hx, hxa⟩, hc⟩ := hF
  refine ⟨⟨S, ?_⟩, ⟨x, fun h => hx ((isAlgebraic_iff ψ hψ x).2 h), ?_⟩, fun a ha => ?_⟩
  · rw [eq_top_iff]; intro z _
    rw [← mem_adjoin_iff ψ hψ, hS]; exact IntermediateField.mem_top
  · exact ⟨fun a => isAlgebraic_sub (fun z => mem_adjoin_iff ψ hψ {x} z) a
      (Algebra.IsAlgebraic.isAlgebraic a)⟩
  · rw [← range_eq ψ hψ]; exact hc a ((isAlgebraic_iff ψ hψ a).2 ha)

end ConstantFieldTransport
end G
end PadicSections
