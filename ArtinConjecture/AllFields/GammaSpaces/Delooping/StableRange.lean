import ArtinConjecture.AllFields.GammaSpaces.StableRange.HomologyTheory
import ArtinConjecture.AllFields.GammaSpaces.StableHomology.TheoryDefs
import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (R : Type) [CommRing R]

theorem Reduced.iteratedDeloop {X : GSp} (h : Reduced X) (N : ℕ) : Reduced ((iteratedDeloop N).obj X) := by
  induction N with
  | zero => exact h
  | succ N ih => exact StableRange.reduced_T ih

theorem exists_raise_deloop : ∃ τ : ch R ⋙ StableRange.raise R ⟶ deloop ⋙ ch R, ∀ X, QuasiIso (τ.app X) := StableRange.exists_raise_T R

theorem isEqv_toDeloopSphere (N : ℕ) {X : GSp} (h : Reduced X) : IsEqv R (toDeloopSphere N h) := 
  StableRange.isEquivalence_of_smashAssembly R (.of_hasPushout _ _) _ (pushout.inl_desc _ _ (StableRange.smashAssembly_subcomplex h (SSet.boundary N)))

theorem exists_stableTheory {p : ℕ} [Fact p.Prime] (h : Tr.HomologyTheory p) :
    ∃ E : StableTheory p, ∀ i, Nonempty (h.H i ≅ free ⋙ E.H i) := by
  obtain ⟨E⟩ := StableRange.nonempty_extension₂ h
  obtain ⟨S, e⟩ := E.exists_theory
  exact ⟨S, e ▸ E.free_iso⟩

theorem exists_stableRangeL : ∃ σ : reducedChains R ⟶ ch R, (∀ X : GSp, (∀ n, StableRange.Lin (X.obj n)) → QuasiIso (σ.app X)) ∧
    ∀ N X i, i + 1 < 2 * N → QuasiIsoAt (σ.app ((iteratedDeloop N).obj X)) i :=
  (StableRange.exists_range R).imp fun _ h => ⟨fun _ hX => ⟨fun i => h (StableRange.addBelow_of_lin R hX (i + 2)) (by omega)⟩,
    fun N X _ => h (StableRange.addBelow_iteratedDeloop R X N)⟩

end ArtinAllFields.GammaSpaceModel
