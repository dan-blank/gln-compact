import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
theorem exists_prefix_sum_telescope {G : Type} [Group G] : ∀ {g : ℕ} (c : Fin g → G) (t : G), ∃ P : Fin g → G, (∀ S : Subgroup G, t ∈ S → (∀ i, P i ∈ S → c i ∈ S) → ∀ i, P i ∈ S) ∧
    ∀ (A : Type) [AddCommGroup A] (f : G → A), ∑ i, (f (P i * c i) - f (P i)) = f (t * (List.ofFn c).prod) - f t
  | 0, _, t => ⟨fun _ => t, fun _ h _ _ => h, by simp⟩
  | g + 1, c, t => by
    obtain ⟨P, h, k⟩ := exists_prefix_sum_telescope (fun i => c i.succ) (t * c 0)
    refine ⟨Fin.cons t P, fun S s m => Fin.cases s (h S (mul_mem s (m 0 s)) fun i => m i.succ), fun A _ f => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, k, List.ofFn_succ, List.prod_cons, mul_assoc]
    abel
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (N : Subgroup X.Q) (K : Type) [NormedField K]
def leftAdditiveFunctions : Submodule K (X.Q → K) where
  carrier := {f | Continuous f ∧ ∀ n ∈ N, ∀ y, f (n * y) = f n + f y}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun n m y => by simp only [Pi.add_apply, a.2 n m, b.2 n m]; ring⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun n m y => by simp only [Pi.smul_apply, a.2 n m, smul_add]⟩
variable {N K} [N.Normal] {f : X.Q → K}
end
end ProPGrothendieck.SurfaceGroupOuterActions.C
