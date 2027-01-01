import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X} 

theorem exists_dvd_factorial_iterate_eq₂ {α : Type} [Finite α] (S : Set α) (T : α → α) (hT : Function.Injective T)
    (hS : ∀ u ∈ S, T u ∈ S) (R : ℕ) (hR : S.ncard < R) (u : α) (hu : u ∈ S) :
    ∃ N, N ∣ R.factorial ∧ T^[N] u = u := by
  classical
  by_contra hc
  have hne : ∀ a b, a < b → b < R → T^[a] u ≠ T^[b] u := fun a b hab hb e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [add_assoc, Function.iterate_add_apply] at e
    exact hc ⟨d + 1, Nat.dvd_factorial (by omega) (by omega), ((hT.iterate a) e).symm⟩
  have hinj : Set.InjOn (fun a => T^[a] u) (Finset.range R : Set ℕ) := fun a ha b hb e => by
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (hne a b h (by simpa using hb))
    · exact h
    · exact absurd e.symm (hne b a h (by simpa using ha))
  have hmem : ∀ a, T^[a] u ∈ S := fun a => by
    induction a with
    | zero => exact hu
    | succ a ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have h1 : (((Finset.range R).image fun a => T^[a] u : Finset α) : Set α) ⊆ S := fun w hw => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    exact hmem a
  have h2 := Set.ncard_le_ncard h1
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_range] at h2
  omega

theorem par_iterate_and_dvd_sub_mul {α β : Type} {h : ℕ} (T : α → α) (par : α → β) (x : β) (clu : α → Fin h → ℤ_[p])
    (c : Fin h → ℤ_[p]) (d : ℤ_[p]) (hp : ∀ u, par u = x → par (T u) = x)
    (hs : ∀ u, par u = x → ∀ i, d ∣ clu (T u) i - (clu u i + c i)) (u : α) (hu : par u = x) (N : ℕ) :
    par (T^[N] u) = x ∧ ∀ i, d ∣ clu (T^[N] u) i - (clu u i + N * c i) := by
  induction N with
  | zero => exact ⟨hu, fun i => by simp⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨hp _ ih.1, fun i => ?_⟩
    have := dvd_add (hs _ ih.1 i) (ih.2 i)
    convert this using 1
    push_cast
    ring

end
end AbsoluteGrothendieck.LevelTower.Pp
