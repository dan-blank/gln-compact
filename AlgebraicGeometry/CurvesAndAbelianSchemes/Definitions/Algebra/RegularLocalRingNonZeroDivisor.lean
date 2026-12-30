import Mathlib

set_option autoImplicit false

noncomputable section

open IsLocalRing

namespace RegularLocalRingQuotientAscent

section GeneratorCounting

variable {A B : Type*} [CommRing A] [CommRing B]

theorem spanFinrank_comap_le_of_surjective {f : A →+* B} (hf : Function.Surjective f)
    {J : Ideal B} (hJ : Submodule.FG J) (hker : Submodule.FG (RingHom.ker f)) :
    (J.comap f).spanFinrank ≤ J.spanFinrank + (RingHom.ker f).spanFinrank := by
  classical
  obtain ⟨s, hscard, hsspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hJ
  obtain ⟨t, htcard, htspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hker
  rw [Ideal.submodule_span_eq] at hsspan htspan

  set S : Finset A := s.image (Function.surjInv hf) with hSdef
  have hfS : ⇑f '' (S : Set A) = (s : Set B) := by
    rw [hSdef, Finset.coe_image, Set.image_image]
    simp [Function.surjInv_eq hf]

  have h1 : Ideal.map f (Ideal.span (S : Set A)) = J := by
    rw [Ideal.map_span, hfS, hsspan]
  have hcomap : J.comap f = Ideal.span (((S ∪ t : Finset A)) : Set A) := by
    calc J.comap f
        = (Ideal.map f (Ideal.span (S : Set A))).comap f := by rw [h1]
      _ = Ideal.span (S : Set A) ⊔ Ideal.comap f ⊥ :=
          Ideal.comap_map_of_surjective f hf _
      _ = Ideal.span (S : Set A) ⊔ RingHom.ker f := by
          rw [← RingHom.ker_eq_comap_bot]
      _ = Ideal.span (S : Set A) ⊔ Ideal.span (t : Set A) := by
          rw [htspan]
      _ = Ideal.span ((S : Set A) ∪ (t : Set A)) := (Ideal.span_union _ _).symm
      _ = Ideal.span (((S ∪ t : Finset A)) : Set A) := by rw [Finset.coe_union]
  rw [hcomap]
  calc (Ideal.span (((S ∪ t : Finset A)) : Set A)).spanFinrank
      ≤ (((S ∪ t : Finset A)) : Set A).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (S ∪ t).finite_toSet
    _ = (S ∪ t).card := Set.ncard_coe_finset _
    _ ≤ S.card + t.card := Finset.card_union_le _ _
    _ ≤ s.card + t.card := by
        have hS : S.card ≤ s.card := Finset.card_image_le
        omega
    _ = J.spanFinrank + (RingHom.ker f).spanFinrank := by rw [hscard, htcard]

theorem spanFinrank_maximalIdeal_le_of_surjective [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing B] (f : A →+* B) (hf : Function.Surjective f)
    (hker : Submodule.FG (RingHom.ker f)) :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank + (RingHom.ker f).spanFinrank := by
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hcomap : Ideal.comap f (maximalIdeal B) = maximalIdeal A :=
    IsLocalRing.maximalIdeal_comap f
  calc (maximalIdeal A).spanFinrank
      = (Ideal.comap f (maximalIdeal B)).spanFinrank := by rw [hcomap]
    _ ≤ (maximalIdeal B).spanFinrank + (RingHom.ker f).spanFinrank :=
        spanFinrank_comap_le_of_surjective hf (IsNoetherian.noetherian _) hker

end GeneratorCounting

section Teeth

def dualNumberFst (K : Type*) [CommRing K] : DualNumber K →+* K where
  toFun := TrivSqZeroExt.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

@[simp] theorem dualNumberFst_apply (K : Type*) [CommRing K] (x : DualNumber K) :
    dualNumberFst K x = TrivSqZeroExt.fst x := rfl

end Teeth

end RegularLocalRingQuotientAscent

end
