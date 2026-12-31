import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule
variable {O K X : Type} [Group O] [TopologicalSpace O] [Field K] [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace X] (χ ψ : O →* K)
def continuousCocycleSubmodule : Submodule K (O → K) where
  carrier := {z | IsContinuousCocycle₃ ψ z}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2 x y, b.2 x y]; ring⟩
  smul_mem' := fun c _ a => ⟨a.1.const_smul c, fun x y => by simp only [Pi.smul_apply, smul_eq_mul, a.2 x y]; ring⟩
variable {χ ψ}
omit [Group O] [TopologicalSpace O] in
theorem continuous_dual_apply_of_pointwise (S : Submodule K (O → K)) [Module.Finite K S] (g : X → S) (h : ∀ y, Continuous fun x => (g x).1 y) (l : Dual K S) : Continuous fun x => l (g x) := by
  have : l ∈ span K (Set.range fun y : O => LinearMap.proj y ∘ₗ S.subtype) := FiniteDimensional.mem_span_of_iInf_ker_le_ker fun z hz => by
    rw [show z = 0 from Subtype.ext (funext fun y => (mem_iInf _).1 hz y)]; exact zero_mem _
  induction this using span_induction with
  | mem _ k => obtain ⟨y, rfl⟩ := k; exact h y
  | zero => exact continuous_const
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_smul c

end ProPGrothendieck.MarkedExtensions₂.B
