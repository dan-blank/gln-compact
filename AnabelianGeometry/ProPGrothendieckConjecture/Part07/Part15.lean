import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part17

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField

def ZP' : Prop := ∀ (K : Type) [Field K] [CharZero K],
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    ∃ F : Subfield K, (∃ s : Finset F, Subfield.closure (s : Set F) = ⊤) ∧ auxiliaryFieldProperty F ∧ Module.Finite F K

example : ZP' ↔ InertiaAuxProperty := by
  simp only [ZP', auxiliaryFieldProperty_iff_characterFiniteOfFiniteOnInertia]
  exact ⟨fun h K _ _ a => (h K a).imp fun _ b => ⟨b.2.2, b.1, b.2.1⟩,
    fun h K _ _ a => (h K a).imp fun _ b => ⟨b.2.1, b.2.2, b.1⟩⟩

theorem mem_subfield_of_closure_generators_mem {K : Type} [Field K] (T : Set K) (S : Subfield (Subfield.closure T))
    (h : ∀ x : Subfield.closure T, x.1 ∈ T → x ∈ S) (x : Subfield.closure T) : x ∈ S := by
  have : Subfield.closure T ≤ S.map (Subfield.closure T).subtype :=
    Subfield.closure_le.2 fun y hy => ⟨⟨y, Subfield.subset_closure hy⟩, h _ hy, rfl⟩
  obtain ⟨y, hy, e⟩ := this x.2
  rwa [← Subtype.ext e]

theorem isFinitelyGeneratedField_subfieldClosure {K : Type} [Field K] (T : Finset K) : IsFinitelyGeneratedField (Subfield.closure (T : Set K)) :=
  ⟨T.preimage Subtype.val Subtype.val_injective.injOn, eq_top_iff.2 fun x _ =>
    mem_subfield_of_closure_generators_mem _ _ (fun _ hy => Subfield.subset_closure (Finset.mem_preimage.2 hy)) x⟩

end FinitelyGeneratedFields
end ProPGrothendieck
