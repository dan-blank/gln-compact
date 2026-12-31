import ArtinConjecture.AllFields.BaseChange.IntersectionLength.Semicontinuity
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa IsLocalRing CutAux
variable {p : ℕ} [Fact p.Prime] {Γ Γ' Γ'' : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommGroup Γ''] [TopologicalSpace Γ''] [IsFiniteZpModule p Γ''] {m m' R R' : ℕ}
variable {W : Type} [CommRing W] [CA.IsCNL W] [PComplete p W] {X X₁ 𝔤 𝔢 : Ideal (Iwasawa W Γ)} [𝔤.IsPrime] [𝔢.IsPrime]
  {A A₁ : Set Γ}

namespace CutAux
variable {B C : Type} [CommRing B] [CommRing C]

theorem map_augIdeal (f : B →+* C) (A : Set Γ) : (augIdeal B A).map (mapCoeff Γ f) = augIdeal C A := by
  simp [augIdeal, Ideal.map_span, Set.image_image]

theorem map_push_augIdeal (ι : Γ' →ₜ* Γ) (A : Set Γ') : (augIdeal B A).map (push B ι).toRingHom = augIdeal B (ι '' A) := by
  simp [augIdeal, Ideal.map_span, Set.image_image]

theorem map_push_maximal (ι : Γ' →ₜ* Γ) :
    (maximalIdeal _).map (push W ι).toRingHom = (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range ι) := by
  rw [maximalIdeal_eq, adicIdeal, Ideal.map_sup, map_push_augIdeal, Set.image_univ, Ideal.map_map, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap]

variable (𝔤) in
def taylor : Iwasawa W Γ →+* Iwasawa 𝔤.ResidueField Γ := (mapCoeff Γ (algebraMap _ 𝔤.ResidueField)).comp (comul W Γ).toRingHom

theorem charP_at {P : Ideal B} [P.IsPrime] (hp : (p : B) ∈ P) : CharP P.ResidueField p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast _ p).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 hp))

theorem cuts_fibre_field {K L : Type} [Field K] [Field L] [CharP L p] (j : K →+* L) (ι : Γ' →ₜ* Γ) {I : Ideal (Iwasawa K Γ')}
    {J : Ideal (Iwasawa L Γ)} (hI : (I.map (mapCoeff Γ' j)).map (push L ι).toRingHom ≤ J) (h : Cuts I m R)
    (h' : Cuts (J ⊔ augIdeal L (Set.range ι)) m' R') : Cuts J (m + m') (R * R') := by
  have : CharP K p := j.charP j.injective p
  have : IsLocalHom ((push L ι).toRingHom.comp (mapCoeff Γ' j)) := ⟨by simp [Iwasawa.isUnit_iff]⟩
  refine Cuts.fibre ((push L ι).toRingHom.comp (mapCoeff Γ' j)) (by rwa [← Ideal.map_map]) h ?_
  rwa [maximalIdeal_eq, adicIdeal, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, ← Ideal.map_map, map_augIdeal, map_push_augIdeal,
    Set.image_univ]
end CutAux

theorem surjective_of_embed (ι : Γ' →ₜ* Γ)
    (h : maximalIdeal _ ≤ X ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range ι)) (f : Iwasawa W Γ) :
    ∃ f', f - push W ι f' ∈ X := by
  rw [sup_assoc, ← map_push_maximal] at h
  let F := (Ideal.Quotient.mk X).comp (push W ι).toRingHom
  have : IsHausdorff ((maximalIdeal _).map F) (Iwasawa W Γ ⧸ X) := by
    rw [← Ideal.map_map]
    refine (IsHausdorff.map_algebraMap_iff (S := Iwasawa W Γ ⧸ X)).2 (IsHausdorff.of_isLocalRing _ _ ?_)
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (Ideal.map_le_iff_le_comap.2 fun x => by simp)
  have hs : Function.Surjective F := surjective_of_mk_map_comp_surjective (I := maximalIdeal _) F <|
    Ideal.Quotient.mk_surjective.forall.2 <| Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨algebraMap W _ (aug W Γ x), by
      rw [RingHom.comp_apply, Ideal.Quotient.eq, ← Ideal.map_map, RingHom.comp_apply, ← map_sub, Ideal.mem_quotient_iff_mem_sup, sup_comm]
      exact h (by simp [Iwasawa.isUnit_iff])⟩
  exact (hs (Ideal.Quotient.mk X f)).imp fun _ h => Ideal.Quotient.eq.1 h.symm

theorem le_span_of_two (ι : Γ' →ₜ* Γ) (ι' : Γ'' →ₜ* Γ) (hΓ : ∀ g, ∃ a b, g = ι a * ι' b)
    (h : maximalIdeal _ ≤ X ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range ι ∩ Set.range ι')) :
    X ≤ Ideal.span ((X : Set _) ∩ (Set.range (push W ι) ∪ Set.range (push W ι'))) := by
  set Y := Ideal.span ((X : Set _) ∩ (Set.range (push W ι) ∪ Set.range (push W ι')))
  by_cases hX : X = ⊤
  · exact le_top.trans ((Ideal.eq_top_iff_one Y).2 (Ideal.subset_span ⟨by simp [hX], .inl ⟨1, map_one _⟩⟩)).ge
  let P : Subgroup (Γ' × Γ'') := (ι.toMonoidHom.comp (.fst _ _)).eqLocus (ι'.toMonoidHom.comp (.snd _ _))
  have : IsFiniteZpModule p P := .subgroup P (isClosed_eq (ι.continuous.comp continuous_fst) (ι'.continuous.comp continuous_snd))
  let i : P →ₜ* Γ' × Γ'' := ⟨P.subtype, continuous_subtype_val⟩
  let j := ι.comp ((ContinuousMonoidHom.fst _ _).comp i)
  have hj : j = ι'.comp ((ContinuousMonoidHom.snd _ _).comp i) := ContinuousMonoidHom.ext fun x => x.2
  have r1 (f) : push W j f ∈ (push W ι).range := ⟨_, push_push _ _ f⟩
  have r2 (f) : push W j f ∈ (push W ι').range := by rw [hj]; exact ⟨_, push_push _ _ f⟩
  have hs := surjective_of_embed (X := X) j (h.trans (sup_le_sup_left (Ideal.span_mono (Set.image_mono
    (by rintro g ⟨⟨a, ha⟩, b, hb⟩; exact ⟨⟨(a, b), ha.trans hb.symm⟩, ha⟩))) _))
  have key (x : Iwasawa W Γ) (hx : x ∈ maximalIdeal _) (hr : x ∈ (push W ι).range ∨ x ∈ (push W ι').range) :
      x ∈ Y ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W (Set.range j) := by
    obtain ⟨f, hf⟩ := hs x
    rw [sup_assoc, ← map_push_maximal]
    refine Submodule.mem_sup.2 ⟨_, Ideal.subset_span ⟨hf, hr.imp (sub_mem · (r1 f)) (sub_mem · (r2 f))⟩, _,
      Ideal.mem_map_of_mem _ (x := f) ?_, sub_add_cancel _ _⟩
    simpa using sub_mem hx (le_maximalIdeal hX hf)
  intro x hx
  obtain ⟨f, hf⟩ := surjective_of_embed (X := Y) j (by
    rw [maximalIdeal_eq]
    refine sup_le (le_sup_right.trans le_sup_left) (augIdeal_le.2 fun g _ => ?_)
    obtain ⟨a, b, rfl⟩ := hΓ g
    convert add_mem (key _ (of_sub_one_mem (ι a)) (.inl ⟨of W a - 1, by simp⟩))
      (Ideal.mul_mem_left _ (of W (ι a)) (key _ (of_sub_one_mem (ι' b)) (.inr ⟨of W b - 1, by simp⟩))) using 1
    rw [map_mul]; ring) x
  have hY : Y ≤ X := Ideal.span_le.2 Set.inter_subset_left
  rw [← sub_add_cancel x (push W j f)]
  exact add_mem hf (Ideal.subset_span ⟨by simpa using sub_mem hx (hY hf), .inl (r1 f)⟩)

end ArtinAllFields.BaseChange₃
