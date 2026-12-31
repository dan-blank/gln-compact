import GaussianModel.FormsAsCovers.GenericFibre.Band.NullModules
import GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Mathlib.CategoryTheory.Abelian.Transfer

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter
open scoped ModuleCat.Algebra

variable (R : Type) [Ring R] [BigLength R]

theorem exists_countable (M : ModuleCat.{0} R) : ∃ v : ℕ → M, elen M ≤ moduleLength R (Submodule.span R (.range v)) := by
  obtain ⟨u, -, lim, mem⟩ := exists_seq_tendsto_sSup (Set.range_nonempty fun s : Finset M => moduleLength R (Submodule.span R (s : Set M))) (OrderTop.bddAbove _)
  choose s e using mem
  obtain ⟨v, h⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_iUnion fun n => (s n).countable_toSet)
  exact ⟨v, (BigLength.elength_le_iSup_fg M).trans <| iSup₂_le fun _ ⟨t, k⟩ => (moduleLength_mono k.ge).trans <|
    (le_of_tendsto' lim fun n => e n ▸ moduleLength_mono (Submodule.span_mono (Set.iUnion_subset_iff.1 h n))).trans' (le_sSup ⟨t, rfl⟩)⟩

instance : EssentiallySmall.{0} (Spaces R) := by
  have : LocallySmall.{0} (Serre.Quot (BigLength.null R)) := ⟨toQuot_surjective.forall.2 fun _ _ => inferInstance⟩
  have : ObjectProperty.EssentiallySmall.{0} (isFinite R) := ⟨.ofObj fun N : Submodule R (ℕ →₀ R) => (toQuot R).obj (.of R (_ ⧸ N)), inferInstance, fun X fin => by
    obtain ⟨M, rfl⟩ := toQuot_surjective X
    obtain ⟨v, le⟩ := exists_countable R M
    rw [← Finsupp.range_linearCombination] at le
    generalize Finsupp.linearCombination R v = f at le
    let i : (⟨(toQuot R).obj (.of R f.range), ne_top_of_le_ne_top fin (moduleLength_submodule_le _)⟩ : Spaces R) ⟶ ⟨_, fin⟩ :=
      ObjectProperty.homMk ((toQuot R).map (ModuleCat.ofHom f.range.subtype))
    have := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f.range.subtype)).2 f.range.injective_subtype
    have : Mono i := (isFinite R).ι.mono_of_mono_map ((toQuot R).map_mono (ModuleCat.ofHom f.range.subtype))
    have := isIso_of_mono_of_len_le i (ENNReal.toReal_mono (ne_top_of_le_ne_top fin (moduleLength_submodule_le _)) le)
    exact ⟨_, ⟨f.ker⟩, ⟨((toQuot R).mapIso f.quotKerEquivRange.toModuleIso ≪≫ (isFinite R).ι.mapIso (asIso i)).symm⟩⟩⟩
  infer_instance

variable [Algebra ℚ R]

end FormsAsCovers.Language
