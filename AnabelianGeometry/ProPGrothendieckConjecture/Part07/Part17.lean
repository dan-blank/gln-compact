import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField

def auxiliaryFieldProperty (F : Type) [Field F] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ), Continuous ψ →
    (∀ s : Ω ≃ₐ[F] Ω, (∃ ι : algebraicClosure F Ω →+* PadicAlgCl p, IsInducedByPadicInertia F ι s) → (ψ ^ (p - 1)) s = 1) →
    ψ ^ (p - 1) = 1

theorem auxiliaryFieldProperty_iff_characterFiniteOfFiniteOnInertia (F : Type) [Field F] : auxiliaryFieldProperty F ↔ CharacterFiniteOfFiniteOnInertia F := by
  constructor
  · intro h p hp Ω _ _ _ ψ h2 hψ H s
    exact DFunLike.congr_fun (h p (hp.out.odd_of_ne_two h2) Ω ψ hψ fun s ⟨ι, hι⟩ => H ι s hι) s
  · intro h p _ h2 Ω _ _ _ ψ hψ H
    exact MonoidHom.ext (h p Ω ψ (by rintro rfl; exact absurd h2 (by decide)) hψ
      fun ι s hι => H s ⟨ι, hι⟩)

def ZT' : Prop := ∀ (F : Type) [Field F] [CharZero F], (∃ s : Finset F, Subfield.closure (s : Set F) = ⊤) →
  ∀ (E : Type) [Field E] [Algebra F E], (∃ t : E, ¬ IsAlgebraic F t ∧ adjoin F {t} = ⊤) →
    auxiliaryFieldProperty F → auxiliaryFieldProperty E

example : ZT' ↔ CharacterVanishingAuxiliary := by
  simp only [ZT', auxiliaryFieldProperty_iff_characterFiniteOfFiniteOnInertia]
  exact ⟨fun h F E _ _ _ _ t a b c => h F a E ⟨t, b, c⟩,
    fun h F _ _ a E _ _ ⟨t, b, c⟩ => h F E t a b c⟩

theorem ringHom_eq_on_adjoin_simple₂ {F Ω C : Type} [Field F] [Field Ω] [Field C] [Algebra F Ω] (t : Ω)
    (f g : Ω →+* C) (h : ∀ a, f (algebraMap F Ω a) = g (algebraMap F Ω a)) (ht : f t = g t)
    (a : F⟮t⟯) : f (algebraMap _ Ω a) = g (algebraMap _ Ω a) := by
  refine RingHom.eqOn_field_closure (s := Set.range (algebraMap F Ω) ∪ {t}) ?_ a.2
  rintro x (⟨b, rfl⟩ | rfl)
  exacts [h b, ht]

end FinitelyGeneratedFields
end ProPGrothendieck
