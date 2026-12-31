import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {n : ℕ}
theorem exists_finset_mem_adjoin_subfield₂ {t : Set F} {a : F} (h : a ∈ adjoin (Qb p) t) : ∃ c : Finset (Qb p), ∀ N : Subfield (Qb p), (c : Set (Qb p)) ⊆ N → a ∈ adjoin N t := by
  classical
  induction h using adjoin_induction with
  | mem y h => exact ⟨∅, fun N _ => subset_adjoin _ _ h⟩
  | algebraMap c => exact ⟨{c}, fun N h => (adjoin N t).algebraMap_mem ⟨c, h (by simp)⟩⟩
  | add _ _ _ _ a b => exact a.elim fun c a => b.elim fun d b => ⟨c ∪ d, fun N h => add_mem (a N (.trans (by simp) h)) (b N (.trans (by simp) h))⟩
  | inv _ _ a => exact a.imp fun c a N h => inv_mem (a N h)
  | mul _ _ _ _ a b => exact a.elim fun c a => b.elim fun d b => ⟨c ∪ d, fun N h => mul_mem (a N (.trans (by simp) h)) (b N (.trans (by simp) h))⟩
end ProPGrothendieck.CurveTowers.M
