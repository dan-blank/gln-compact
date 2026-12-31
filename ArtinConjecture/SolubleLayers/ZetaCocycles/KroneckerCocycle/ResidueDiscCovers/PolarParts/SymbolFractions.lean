import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.MeromorphicFractions
noncomputable section
open Set
open scoped Matrix
namespace ArtinSoluble.C.Rec.Disc.Sym
variable {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {D : Disc p ι X}
  {P f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]} {g u : X → ℂ_[p]} {α : M p ι} {W : Set V}

theorem sub_mul (h : D.IsFin α) (hg : g ∈ D.hol) (hu : u ∈ D.hol) : D.mul (g - u) α = D.mul g α - D.mul u α := by
  rw [eq_sub_iff_add_eq, ← h.add_mul (sub_mem hg hu) hu, sub_add_cancel]

theorem mem_iff (h : D.IsSys P) (hg : g ∈ D.hol) : g ∈ D.ideal P ↔ D.mul g (D.inv P) = 0 := by
  simpa [show ∃ r, r ∈ D.int from ⟨0, zero_mem _⟩] using (h.norm_le_iff hg 0).symm

theorem closed (h : D.IsSys P) (hg : g ∈ D.hol) (a : D.Approx (D.ideal P) g) : g ∈ D.ideal P := by
  obtain ⟨ρ, l, B, H⟩ := h.isFin.norm_mul_le
  refine (mem_iff h hg).2 (Symb.eq_of_close fun ε hε => ?_)
  obtain ⟨δ, d0, d1⟩ := exists_pos_mul_lt hε B
  obtain ⟨u, hu, e⟩ := a ρ l δ d0
  have m := ReciprocityFractions.toHol hu (Div.sys_hol h)
  rw [← (mem_iff h m).1 hu, ← sub_mul h.isFin hg m]
  exact (H _ (sub_mem hg m) δ e).trans d1.le

end ArtinSoluble.C.Rec.Disc.Sym
