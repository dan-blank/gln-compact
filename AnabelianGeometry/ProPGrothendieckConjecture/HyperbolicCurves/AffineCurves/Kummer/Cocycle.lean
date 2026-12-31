import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem exists_kummer_cocycle {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {u : X.Ω} (u0 : u ≠ 0) : ∃ (r : ℕ → X.Ω) (κ : X.Au → ℤ_[p]), (∀ m, r m ^ p ^ m = u) ∧
    (∀ s : X.Au, s u = u → ∀ m, s (r m) = X.c (rootOfUnityPadicPow X m (κ s)) * r m) ∧ (∀ s t : X.Au, s u = u → t u = u → κ (s * t) = κ s + X.χ s * κ t) ∧
    (∀ s : X.Au, (∀ m, s (r m) = r m) → κ s = 0) ∧ Tendsto (fun s => zC p (κ s)) (automorphismGermFilter X) (𝓝 0) := by
  obtain ⟨r, rfl, h⟩ := exists_rootTower u
  choose! κ a b using fun (s : X.Au) (hs : s (r 0) = r 0) => existsUnique_km_of_fixed h u0 hs
  simp only [km_iff_apply_eq_rootOfUnityPadicPow_mul] at a b
  refine ⟨r, κ, rootTower_pow_pow_eq_initial h, a, fun s t x y => (b _ (by rw [AlgEquiv.mul_apply, y, x]) _ fun m => ?_).symm, fun s x => (b s (x 0) 0 fun m => by simp [x, rootOfUnityPadicPow_zero]).symm,
    Metric.tendsto_nhds.2 fun ε e => ?_⟩
  · rw [AlgEquiv.mul_apply, a t y, map_mul, a s x, ← c_res_eq_apply_c, ← mul_assoc, ← map_mul, ← rootOfUnityPadicPow_add_cyclotomicChar_mul]; rfl
  · obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p e
    refine ⟨{r 0, r m}, Set.toFinite _, fun s hs => ?_⟩
    have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
    have k := a s (mem_Fx_iff_forall_apply_eq.1 hs _ (.inl (.inl rfl))) m
    rw [mem_Fx_iff_forall_apply_eq.1 hs _ (.inl (.inr rfl)), eq_comm, mul_eq_right₀ (rootTower_ne_zero h u0 m), map_eq_one_iff _ X.c.injective, rootOfUnityPadicPow, ← pow_zero (X.ζ m),
      primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m), ZMod.natCast_zmod_val, Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at k
    show dist _ _ < ε
    rw [dist_zero_right, norm_zC₂]
    exact k.trans_lt hm
end ProPGrothendieck.HyperbolicCurves
