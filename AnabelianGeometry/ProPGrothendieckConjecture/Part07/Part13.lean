import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial IntermediateField

def ZG' : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (t : Ω) (p : ℕ) [Fact p.Prime]
  (ψ : (Ω ≃ₐ[IntermediateField.adjoin K {t}] Ω) →* ℤ_[p]ˣ), (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  Cv (IntermediateField.adjoin K {t}) ∅ → Odd p → Continuous ψ → Ge (IntermediateField.adjoin K {t}) ≤ (ψ ^ (p - 1)).ker

example : ZG' ↔ InvariantCharactersOnLineVanish := by
  constructor
  · intro h K Ω _ _ _ _ _ L hL hK t ht p _ ψ hp hψ s hs
    subst ht
    exact h K Ω t p ψ hK hL ((Fact.out : p.Prime).odd_of_ne_two hp) hψ hs
  · intro h K Ω _ _ _ _ _ t p _ ψ hK hL hp hψ s hs
    exact h K Ω _ hL hK t rfl p ψ (by rintro rfl; exact absurd hp (by decide)) hψ s hs

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}

theorem mem_geometricGroup_iff_forall_isAlgebraic (g : Ω ≃ₐ[L] Ω) : g ∈ Ge L ↔ ∀ x, IsAlgebraic K x → g x = x := by
  unfold Ge
  rw [mem_fixingSubgroup_iff]
  rfl

theorem isAlgebraic_of_pow_eq_one₃ {N : ℕ} (hN : N ≠ 0) {z : Ω} (hz : z ^ N = 1) : IsAlgebraic K z :=
  IsAlgebraic.of_pow (Nat.pos_of_ne_zero hN) (hz ▸ isAlgebraic_one)

theorem conj_mem_geometricGroup₃ (σ : Ω ≃ₐ[L] Ω) {g : Ω ≃ₐ[L] Ω} (hg : g ∈ Ge L) : σ * g * σ⁻¹ ∈ Ge L := by
  rw [mem_geometricGroup_iff_forall_isAlgebraic] at hg ⊢
  intro x hx
  have : IsAlgebraic K (σ⁻¹ x) := hx.algHom ((σ⁻¹).restrictScalars K).toAlgHom
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ this]
  exact σ.apply_symm_apply x

variable [CharZero K] [IsAlgClosed Ω]

theorem exists_ne_zero_eigenvector_geometricGroup (km : KummerResolvents) (hL : Cv L ∅) {p : ℕ} [Fact p.Prime] (ψ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ) (hψ : Continuous ψ)
    (κ : ℤ_[p]ˣ →* Ωˣ) (hκ : IsLocallyConstant κ) {N : ℕ} (hN : N ≠ 0) (h1 : ∀ u, (κ u : Ω) ^ N = 1) :
    ∃ r ≠ 0, ∀ g ∈ Ge L, g r = κ (ψ g) * r := by
  have := hL.2.2.2.1
  have : IsAlgClosure L Ω := ⟨inferInstance, this⟩
  have : CharZero L := algebraRat.charZero _
  obtain ⟨r, hr, h⟩ := km L Ω (Ge L) ((κ.comp ψ).comp (Ge L).subtype)
    (hκ.comp_continuous (hψ.comp continuous_subtype_val))
    (fun g h => (mem_geometricGroup_iff_forall_isAlgebraic g.1).1 g.2 _ (isAlgebraic_of_pow_eq_one₃ hN (h1 _)))
  exact ⟨r, hr, fun g hg => h ⟨g, hg⟩⟩

theorem mem_sup_algebraicClosure_of_geometricGroup_fixed (hL : Cv L ∅) (x : Ω) (h : ∀ g ∈ Ge L, g x = x) : x ∈ L ⊔ algebraicClosure K Ω := by
  have := hL.2.2.2.1
  have : IsAlgClosure L Ω := ⟨inferInstance, this⟩
  have : CharZero L := algebraRat.charZero _
  have : IsGalois L Ω := {}
  let M : IntermediateField L Ω := extendScalars (le_sup_left : L ≤ L ⊔ algebraicClosure K Ω)
  have : x ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, mem_fixedField_iff]
    intro g hg
    refine h g ((mem_geometricGroup_iff_forall_isAlgebraic g).2 fun y hy => ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff M g).1 hg y
      ((le_sup_right : algebraicClosure K Ω ≤ L ⊔ _) (mem_algebraicClosure_iff.2 hy))
  exact this

end

end FinitelyGeneratedFields
end ProPGrothendieck
