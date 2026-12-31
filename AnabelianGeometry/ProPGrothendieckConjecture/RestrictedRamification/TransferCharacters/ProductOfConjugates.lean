import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.FrobeniusData

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.H
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
theorem nonempty_mulEquiv_zmod_of_isCyclic {Q : Type} [Group Q] {n : ℕ} (h : Nat.card Q = n) (c : IsCyclic Q) : Nonempty (Q ≃* Multiplicative (ZMod n)) := by
  subst h; exact ⟨(zmodCyclicMulEquiv c).symm⟩
theorem exists_eq_ker_of_index_eq_prime (N : Subgroup G) [N.Normal] (h : N.index = p) : ∃ χ : G →* Multiplicative (ZMod p), N = χ.ker := by
  have c : Nat.card (G ⧸ N) = p := h
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_of_isCyclic c (isCyclic_of_prime_card c)
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' N), ?_⟩
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  show _ ↔ e _ = 1
  rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
end
end ProPGrothendieck.RestrictedRamification.H
