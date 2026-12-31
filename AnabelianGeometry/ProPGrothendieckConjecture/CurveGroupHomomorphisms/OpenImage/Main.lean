import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.Descent

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable {p : ℕ} [Fact p.Prime] {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
  [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [T2Space E] {j : Q →* E} {φ : (Ω ≃ₐ[L] Ω) →* E}

omit [Fact p.Prime] [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace E] [T2Space E] in
theorem exists_geometricGroup_hom_of_comap_range_eq (j2 : Function.Injective j) (e : j.range.comap φ = Ge L) : ∃ h : Ge L →* Q, ∀ s, j (h s) = φ s.1 :=
  ⟨(MonoidHom.ofInjective j2).symm.toMonoidHom.comp ((φ.comp (Ge L).subtype).codRestrict _ fun s => e.ge s.2),
    fun _ => congrArg Subtype.val ((MonoidHom.ofInjective j2).apply_symm_apply _)⟩

omit [Fact p.Prime] in
theorem exists_geometric_part_qt {C} (j1 : Continuous j) (j2 : Function.Injective j) (f1 : Continuous φ) (e : j.range.comap φ = Ge L)
    (hN : (Ge L).Normal) (hn : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) :
    ∃ h : Ge L →* φ.range.comap j, (∀ s, j (h s) = φ s.1) ∧ IsStableUnramifiedProPQuotient L C p h := by
  obtain ⟨h, hh⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 e
  have hm : ∀ s, h s ∈ φ.range.comap j := fun s => ⟨s.1, (hh s).symm⟩
  have hk : ∀ s, φ s.1 = 1 → s ∈ (h.codRestrict _ hm).ker := fun s hs =>
    Subtype.ext (j2 ((hh s).trans (hs.trans (map_one j).symm)))
  refine ⟨h.codRestrict _ hm, hh, Continuous.subtype_mk ?_ _, ?_, fun s hs => hk s (hn s hs), ⟨?_⟩⟩
  · refine (j1.isClosedEmbedding j2).isEmbedding.continuous_iff.2 ?_
    exact (f1.comp continuous_subtype_val).congr fun s => (hh s).symm
  · rintro ⟨v, s, hs⟩
    exact ⟨⟨s, e.le ⟨v, hs.symm⟩⟩, Subtype.ext (j2 ((hh _).trans hs))⟩
  · rintro _ ⟨t, ht, rfl⟩ s
    refine ⟨⟨_, hN.conj_mem _ t.2 s⟩, hk _ ?_, rfl⟩
    have : h t = 1 := congrArg Subtype.val ht
    rw [map_mul, map_mul, ← hh, this]; simp
end

end ProPGrothendieck
