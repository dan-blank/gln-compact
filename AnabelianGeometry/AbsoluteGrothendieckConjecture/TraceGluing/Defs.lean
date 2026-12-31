import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs

namespace AbsoluteGrothendieck.AdicCharacterTraces
open AbsoluteGrothendieck.GenusZeroProLGluing (A1)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section Tr
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def ContinuousLadicHoms (N : Subgroup E) : Submodule ℚ_[l] (N → ℚ_[l]) where
  carrier := {lam | Continuous lam ∧ ∀ u v : N, lam (u * v) = lam u + lam v}
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun u v => by
    simp only [Pi.add_apply, ha.2 u v, hb.2 u v]; ring⟩
  smul_mem' := fun c {a} ha => ⟨ha.1.const_smul c, fun u v => by
    simp only [Pi.smul_apply, ha.2 u v, smul_add]⟩
def act (N : Subgroup E) [N.Normal] (e : E) : ContinuousLadicHoms l N →ₗ[ℚ_[l]] ContinuousLadicHoms l N :=
  (LinearMap.funLeft ℚ_[l] ℚ_[l] (MulAut.conjNormal e⁻¹ : N → N)).restrict fun lam h =>
    ⟨h.1.comp (continuous_induced_rng.2 (by
      show Continuous fun u : N => e⁻¹ * (u : E) * e⁻¹⁻¹
      fun_prop)), fun u v => by simp only [LinearMap.funLeft_apply, map_mul, h.2]⟩
def Tr (N : Subgroup E) [N.Normal] (e : E) : ℚ_[l] := LinearMap.trace ℚ_[l] (ContinuousLadicHoms l N) (act l N e)
end Tr

section De
variable {G : Type} [Group G] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
omit [IsTopologicalGroup E] in
def Chr (pr : E →* G) (N : Subgroup E) : Prop := N ≤ pr.ker ∧ IsOpen {f : pr.ker | (f : E) ∈ N} ∧
  ∀ α : MulAut pr.ker, Continuous α → ∀ f : pr.ker, (f : E) ∈ N → (α f : E) ∈ N
def TrEq (pr : E →* G) (N : Subgroup E) [N.Normal] (δ : MulAut pr.ker) : Prop :=
  ∃ W : Subgroup E, IsOpen (W : Set E) ∧ ∀ e ∈ W, ∀ s : pr.ker, Tr l N ((δ s : E) * e) = Tr l N ((s : E) * e)
def PreservesClassesAndTraces (pr : E →* G) {n : ℕ} (x : Fin n → pr.ker) (δ : MulAut pr.ker) : Prop :=
  A1 x δ ∧ ∀ (N : Subgroup E) [N.Normal], Chr pr N → TrEq l pr N δ
end De

end
end AbsoluteGrothendieck.AdicCharacterTraces
