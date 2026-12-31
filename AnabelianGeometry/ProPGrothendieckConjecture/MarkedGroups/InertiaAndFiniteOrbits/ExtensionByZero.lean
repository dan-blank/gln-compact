import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.AdditiveMapsDescent

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {Q G E E₁ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group E₁] [TopologicalSpace E₁] [IsTopologicalGroup E₁] [T2Space E₁]
  {N : Subgroup Q} {q : N →* G} {R : OpenSubgroup E} {m : R →* E₁}
theorem isOpenMap_of_continuous_surjective (c : Continuous m) (s : Function.Surjective m) : IsOpenMap m :=
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : IsTopologicalGroup R := inferInstanceAs (IsTopologicalGroup R.toSubgroup)
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap
theorem sl_dn (c : Continuous m) (s : Function.Surjective m) {P : E → Prop} (h : ∀ᶠ e in 𝓝 1, P e) : ∀ᶠ a in 𝓝 1, ∃ e : R, P e ∧ m e = a :=
  m.map_one ▸ (isOpenMap_of_continuous_surjective c s).image_mem_nhds ((continuous_subtype_val.tendsto' (1 : R) 1 rfl).eventually h)
theorem sl_up (c : Continuous m) {P : E₁ → Prop} (h : ∀ᶠ a in 𝓝 1, P a) : ∀ᶠ e in 𝓝 (1 : E), ∃ d : R, P (m d) ∧ d.1 = e :=
  R.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := (1 : R)) ((c.tendsto' 1 1 m.map_one).eventually h)
variable {κ : E →* MulAut Q} {κ₁ : E₁ →* MulAut G} {r : E → padicAbsGaloisGroup p} {r₁ : E₁ → padicAbsGaloisGroup p} {S : Set E} {S₁ : Set E₁}
  (o : IsOpen (N : Set Q)) (hq : Up p N q) (c : Continuous m) (s : Function.Surjective m) (hN : ∀ e, ∀ u ∈ N, κ e u ∈ N)
  (hk : ∀ (e : R) (u v : N), v.1 = κ e u → q v = κ₁ (m e) (q u)) (hr : ∀ e : R, r₁ (m e) = r e) (hS : ∀ e : R, m e ∈ S₁ ↔ e.1 ∈ S)
include o hq c s hN hk hr hS
theorem sl_res (A : OpenSubgroup G) : ∃ (O : OpenSubgroup Q) (t : O →* A) (s : A → O), Continuous t ∧ (∀ a, t (s a) = a) ∧ (∀ u : N, u.1 ∈ O ↔ q u ∈ A) ∧ (∀ (u : O) (v : N), u.1 = v.1 → (t u).1 = q v) ∧
    ∀ ψ : O → ℂ_[p], Continuous ψ → (∀ u v, ψ (u * v) = ψ u + ψ v) → Continuous (ψ ∘ s) ∧ (∀ u v, ψ (s (u * v)) = ψ (s u) + ψ (s v)) ∧ (∀ u, ψ (s (t u)) = ψ u) ∧ ∀ z : padicAbsGaloisGroup p → ℂ_[p],
      (∀ᶠ e in 𝓝 (1 : E), e ∈ S → ∀ u v : O, (v : Q) = κ e u → ψ v = z (r e) * r e • ψ u) → ∀ᶠ e in 𝓝 (1 : E₁), e ∈ S₁ → ∀ u v : A, (v : G) = κ₁ e u → ψ (s v) = z (r₁ e) * r₁ e • ψ (s u) := by
  obtain ⟨O, t, σ, le, tc, ts, mO, tq, H⟩ := sl_fac o hq A
  refine ⟨O, t, σ, tc, ts, mO, tq, fun ψ a b => ⟨(H ψ a b).1, (H ψ a b).2.1, (H ψ a b).2.2, fun z h => (sl_dn c s h).mono ?_⟩⟩
  rintro _ ⟨e, h, rfl⟩ i u v w
  have k : q ⟨_, hN e _ (le (σ u).2)⟩ = v := by rw [hk e ⟨_, le (σ u).2⟩ _ rfl, ← tq (σ u) _ rfl, ts, w]
  rw [hr, ← h ((hS e).1 i) (σ u) ⟨_, (mO ⟨_, hN e _ (le (σ u).2)⟩).2 (k ▸ v.2)⟩ rfl, ← (H ψ a b).2.2 ⟨κ e _, _⟩]
  exact congrArg (ψ ∘ σ) (Subtype.ext ((tq _ _ rfl).trans k).symm)
theorem weights_level_of_weights (h : HasWeightsZeroOneAlong p (κ ·) r S) : HasWeightsZeroOneAlong p (κ₁ ·) r₁ S₁ := fun A f fc => by
  obtain ⟨O, t, σ, tc, ts, -, -, H⟩ := sl_res o hq c s hN hk hr hS A
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] σ) (h O (f.comp t) (fc.comp tc))
  rw [Submodule.map_span] at this
  convert Submodule.span_mono _ this using 1
  · exact funext fun a => congrArg (fun x => (f x).toAdd) (ts a).symm
  · rintro _ ⟨ψ, ⟨a, b, k, l, h⟩, rfl⟩
    exact ⟨(H ψ a b).1, (H ψ a b).2.1, k, l, (H ψ a b).2.2.2 (fun σ => zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ k) h⟩
end ProPGrothendieck.MarkedSurfaceGroups
