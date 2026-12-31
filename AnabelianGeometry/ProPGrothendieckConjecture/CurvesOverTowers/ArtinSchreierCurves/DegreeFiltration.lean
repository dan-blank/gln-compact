import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.Defs
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Polynomial Module
open scoped Classical
section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] (w : V → ℕ) (M : ℕ → Submodule k V)
def IsDegreeFiltration : Prop := (∀ g n, g ∈ M n ↔ g = 0 ∨ w g < n) ∧ ∀ g ≠ 0, ∀ h ∈ M (w g + 1), ∃ c : k, h - c • g ∈ M (w g)
variable {w M} (f : IsDegreeFiltration w M) (I : Submodule k V)
include f
theorem IsDegreeFiltration.mo (n) : M n ≤ M (n + 1) := fun g m => (f.1 _ _).2 (((f.1 _ _).1 m).imp_right Nat.lt_succ_of_lt)
theorem IsDegreeFiltration.no {n} (h : ¬ ∃ g ∈ I, g ≠ 0 ∧ w g = n) : I ⊓ M (n + 1) = I ⊓ M n := le_antisymm (fun g m => ⟨m.1, (f.1 _ _).2 (or_iff_not_imp_left.2 fun o =>
  (Nat.le_of_lt_succ (((f.1 _ _).1 m.2).resolve_left o)).lt_of_ne fun e => h ⟨g, m.1, o, e⟩)⟩) (inf_le_inf_left _ (f.mo n))
theorem IsDegreeFiltration.st (n) : Module.Finite k ↥(I ⊓ M n) ∧ finrank k ↥(I ⊓ M (n + 1)) = finrank k ↥(I ⊓ M n) + if ∃ g ∈ I, g ≠ 0 ∧ w g = n then 1 else 0 := by
  have a : ∀ g ∈ I, g ≠ 0 → I ⊓ M (w g + 1) = I ⊓ M (w g) ⊔ .span k {g} := fun g m o => le_antisymm (fun h q => (f.2 g o h q.2).elim fun c e => Submodule.mem_sup.2 ⟨h - c • g, Submodule.mem_inf.2 ⟨sub_mem q.1 (I.smul_mem c m), e⟩, _, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, sub_add_cancel ..⟩)
    (sup_le (inf_le_inf_left _ (f.mo _)) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨m, (f.1 _ _).2 (.inr (by simp))⟩))
  have b : Module.Finite k ↥(I ⊓ M n) := by
    induction n with
    | zero => rw [show I ⊓ M 0 = ⊥ from bot_unique fun g m => by simpa using (f.1 _ _).1 m.2]; infer_instance
    | succ n ih =>
      by_cases h : ∃ g ∈ I, g ≠ 0 ∧ w g = n
      · obtain ⟨g, m, o, rfl⟩ := h; rw [a g m o]; infer_instance
      · rwa [f.no I h]
  refine ⟨b, ?_⟩
  split_ifs with h
  · obtain ⟨g, m, o, rfl⟩ := h
    rw [a g m o, ← finrank_span_singleton (K := k) o, ← Submodule.finrank_sup_add_finrank_inf_eq, disjoint_iff.1 (Submodule.disjoint_span_singleton_of_notMem fun q => by simpa [o] using (f.1 _ _).1 q.2), finrank_bot, add_zero]
  · rw [f.no I h, add_zero]
theorem IsDegreeFiltration.ev [Module.Finite k (V ⧸ I)] : ∃ n₀, ∀ n ≥ n₀, finrank k ↥(I ⊓ M n) + finrank k (V ⧸ I) = finrank k ↥(⊤ ⊓ M n) := by
  have mo := monotone_nat_of_le_succ f.mo
  obtain ⟨n₀, h⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨fun n => (M n).map I.mkQ, fun a b l => Submodule.map_mono (mo l)⟩
  refine ⟨n₀, fun n l => ?_⟩
  have := (f.st ⊤ n).1
  rw [top_inf_eq] at this ⊢
  rw [← (I.mkQ.domRestrict (M n)).finrank_range_add_finrank_ker, add_comm, LinearMap.range_domRestrict, show (M n).map I.mkQ = ⊤ from top_unique (I.mkQ_surjective.forall.2 fun g _ =>
    ((h _ (le_add_right l)).symm.trans (h n l)).le ⟨g, (f.1 g (n + (w g + 1))).2 (.inr (by omega)), rfl⟩), finrank_top, LinearMap.ker_domRestrict, Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]
end
variable {p : ℕ} [hp : Fact p.Prime] {κ : ArtinSchreierExponent₂ p}
end ProPGrothendieck.CurvesOverTowers.N
