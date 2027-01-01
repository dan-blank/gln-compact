import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.FineStep02

namespace AbsoluteGrothendieck.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W77 (NonprincipalUltrafilter)
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem exists_eventually_eq_of_eventually_lt (f : ℕ → ℕ) (B : ℕ) (h : ∀ᶠ t in NonprincipalUltrafilter, f t < B) : ∃ a, ∀ᶠ t in NonprincipalUltrafilter, f t = a := by
  have : ∀ᶠ t in NonprincipalUltrafilter, ∃ a : Fin B, f t = a := h.mono fun t ht => ⟨⟨_, ht⟩, rfl⟩
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 this
  exact ⟨a, ha⟩

theorem exists_rep_clu_add_beta_residue {M M' : L0.Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') {μ C : ℝ} (h : s.Fine μ C)
    {XX : Finset z.G.CC} (hX : z.Reps XX) {x' : z'.G.CC} (hx : z'.Cl x') :
    ∃ x ∈ XX, ∃ r : Fin M.h → ZMod (p ^ s.k), s.Clu x' (x + z.β fun i => ((r i).val : ℤ_[p])) := by
  obtain ⟨κ, h1, -⟩ := h.2.2.2.1 x' hx
  obtain ⟨x, h2, a, rfl⟩ := hX.2.2 κ h1.1
  have : ∀ i, ∃ b : ℤ_[p], ((PadicInt.toZModPow s.k (a i)).val : ℤ_[p]) - a i = (p : ℤ_[p]) ^ s.k * b := fun i => by
    haveI : NeZero (p ^ s.k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    refine Ideal.mem_span_singleton.1 ?_
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  choose b hb using this
  refine ⟨x, h2, fun i => PadicInt.toZModPow s.k (a i), _, b, h1, ?_⟩
  rw [add_assoc, ← top_beta_add]
  congr 2
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hb]
  ring

end
end AbsoluteGrothendieck.LevelTower.Fm
