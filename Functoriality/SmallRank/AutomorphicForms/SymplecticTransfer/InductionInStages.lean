import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.BlockEmbeddings
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
open NumberField Matrix PiTensorProduct Function
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Lt
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer Lc
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem key {I : Type} [Fintype I] [DecidableEq I] {G X : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] (ρ : ∀ i, Rp (G i)) (ha : ∀ i, Admis (ρ i).π)
    (T : ∀ i, (ρ i).Y →ₗ[ℂ] (G i → X i)) (hi : ∀ i, Injective (T i)) (he : ∀ i g y, T i ((ρ i).π g y) = rt g (T i y))
    (J : ∀ i, Subgroup (G i)) (hJ : ∀ i, IsOpen (J i : Set (G i))) (Φ : (∀ i, G i) → ⨂[ℂ] i, X i)
    (h1 : ∀ l i, ∀ j ∈ J i, Φ (l * Pi.mulSingle i j) = Φ l)
    (h2 : ∀ l i (c : (⨂[ℂ] i, X i) →ₗ[ℂ] X i), (∀ (f : ∀ j, Module.End ℂ (X j)), (∀ j ≠ i, ∀ y, f j y = y) →
      ∀ t, c (map f t) = f i (c t)) → ∃ y, T i y = fun h => c (Φ (update l i h))) :
    ∃ y, ∀ l, Φ l = map (fun i => LinearMap.proj (l i) ∘ₗ T i) y := by
  choose W hW fx using fun i => (ha i).2 (J i) (hJ i)
  let U : ∀ i, (ρ i).Y →ₗ[ℂ] (G i × Module.Dual ℂ (X i) → ℂ) := fun i =>
    LinearMap.pi fun b => b.2 ∘ₗ LinearMap.proj b.1 ∘ₗ T i
  have := span_prod (fun i => (W i).map (U i)) (fun x => pd (fun i => (x i).2) (Φ fun i => (x i).1)) fun x i => by
    obtain ⟨c, c1, c2⟩ := contr1 i fun i => (x i).2
    obtain ⟨y, hy⟩ := h2 (fun i => (x i).1) i c c2
    refine ⟨y, fx i y fun j hj => hi i ?_, funext fun b => ?_⟩
    · rw [he, hy]; funext h
      show c _ = c _
      rw [← h1 (update _ i h) i j hj]
      congr 2; funext k
      by_cases e : k = i
      · subst e; simp
      · simp [e]
    · show b.2 (T i y b.1) = _
      rw [hy, c1]
      congr 2 <;> funext k <;> by_cases e : k = i <;> first | (subst e; simp) | simp [e]
  have : ∃ y, ∀ x : ∀ i, G i × Module.Dual ℂ (X i), pd (fun i => (x i).2) (Φ fun i => (x i).1) =
      pd (fun i => (x i).2) (map (fun i => LinearMap.proj (x i).1 ∘ₗ T i) y) := by
    refine Submodule.span_induction (p := fun Ψ _ => ∃ y, ∀ x, Ψ x =
      pd (fun i => (x i).2) (map (fun i => LinearMap.proj (x i).1 ∘ₗ T i) y)) ?_ ⟨0, by simp⟩ ?_ ?_ this
    · rintro _ ⟨f, hf, rfl⟩
      choose y _ hy using hf
      exact ⟨tprod ℂ y, fun x => by simp [pd_tprod_eq_prod, ← hy, U]⟩
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, fun x => by simp [ha, hb]⟩
    · rintro c _ _ ⟨a, ha⟩; exact ⟨c • a, fun x => by simp [ha]⟩
  obtain ⟨y, hy⟩ := this
  exact ⟨y, fun l => sub_eq_zero.1 (eq_zero_of_forall_pd_eq_zero fun μ => by rw [map_sub, sub_eq_zero]; exact hy fun i => (l i, μ i))⟩
end AutomorphicRepresentationsGL.Lt
