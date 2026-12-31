import AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open IntermediateField
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A L : IntermediateField K Ω) [Normal K A]

theorem gh_cont [Algebra.IsAlgebraic L Ω] : Continuous (restrictRestrictAlgEquivMapHom K A L Ω) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  let b := Module.finBasis K E
  have : ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, ∀ i, s (b i).1.1 = (b i).1.1 :=
    Filter.eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := L) (b i).1.1).mem_nhds (one_mem _)
  refine this.mono fun s hs => hU ?_
  have e : (restrictRestrictAlgEquivMapHom K A L Ω s).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => Subtype.ext ((restrictRestrictAlgEquivMapHom_apply A L s (b i).1).trans (hs i))
  intro x
  exact LinearMap.congr_fun e x

theorem gh_surj [IsGalois L Ω] [IsGalois K A] (h : algebraicClosure K L = ⊥) :
    Function.Surjective (restrictRestrictAlgEquivMapHom K A L Ω) := by
  let H : ClosedSubgroup (A ≃ₐ[K] A) := ⟨(restrictRestrictAlgEquivMapHom K A L Ω).range, (isCompact_range (gh_cont A L)).isClosed⟩
  have e : fixedField H.1 = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨y, hy⟩ : x.1 ∈ (⊥ : IntermediateField L Ω) := by
      refine (InfiniteGalois.mem_bot_iff_fixed _).2 fun φ => ?_
      rw [← restrictRestrictAlgEquivMapHom_apply A L φ x]
      exact congrArg Subtype.val ((mem_fixedField_iff _ _).1 hx _ ⟨φ, rfl⟩)
    have hy' : y.1 = x.1 := hy
    have : y ∈ algebraicClosure K L := by
      rw [mem_algebraicClosure_iff, isAlgebraic_iff, hy', ← isAlgebraic_iff]
      exact Algebra.IsAlgebraic.isAlgebraic x
    rw [h] at this
    obtain ⟨z, rfl⟩ := this
    exact ⟨z, Subtype.ext hy'⟩
  have := InfiniteGalois.fixingSubgroup_fixedField H
  rw [e, fixingSubgroup_bot] at this
  exact MonoidHom.range_eq_top.1 this.symm
end

end FinitelyGeneratedFields
end ProPGrothendieck
