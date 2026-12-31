import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {l : Q → ℂ_[p]} {z : ℂ_[p]} (hp : p ≠ 2)
theorem kummerCocycle_mul {r : ℕ → X.Ω} {s t : X.Au} {a b : ℤ_[p]} (h : X.Km r s a) (k : X.Km r t b) : X.Km r (s * t) (a + X.χ s * b) := km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun m => by
  rw [AlgEquiv.mul_apply, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 k, map_mul, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 h, ← c_res_eq_apply_c, ← mul_assoc, ← map_mul, ← rootOfUnityPadicPow_add_cyclotomicChar_mul]; rfl
include hp
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (A : Cu X Q)
omit [T2Space Q] in
theorem galois_action_on_inertia_cyclotomic {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {γ : X.Au} (m : γ ∈ A.J) (e : γ • V = V) : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l (κ (A.π γ)) = zC p (X.χ s) * l (A.π γ) := by
  by_cases c : V ∈ X.PP A.t A.Bᶜ
  · exact ⟨∅, Set.finite_empty, fun s _ κ _ l h => by rw [A.mp.ur V c γ m e, map_one, trivial_cocycle_map_one h, mul_zero]⟩
  obtain ⟨w, w', pm⟩ := exists_pm_iff_pl_and_notMem_PP.2 ⟨v, c⟩
  obtain ⟨r, rfl, rr⟩ := exists_rootTower w
  obtain ⟨tr, -, -, q, -⟩ := transcendental_and_mem_adjoin_and_pm_smul A.mp.rc.1 pm
  have r0 : r 0 ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have fx : ∀ g ∈ A.J, g ∈ X.PointwiseFixingSubgroup (insert (r 0) X.ConstantField₃) := fun g o => q.ge (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (A.mp.ft o) _ rfl, fun a => mem_Fx_iff_forall_apply_eq.1 (A.mp.rc.2.2.1 o) _ ⟨a, rfl⟩⟩)
  refine nearOne_mono (nearOne_and (nearOne_smul_place_eq v (homomorphismSpace_gm_of_rc A.mp.rc)) (show HoldsNearIdentity₃ X fun s => s (r 0) = r 0 from ⟨{r 0}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩)) fun s ⟨⟨g, g1, g2⟩, sr⟩ κ G l h => ?_
  obtain ⟨k, a, H, -, -, h3⟩ := hv_holds₂ p X hp A.t A.B _ (l ∘ A.π) (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ h) (fun _ o => A.mp.ft o.1) A.mp.ne
  have m1 := (G.2 γ m).1
  have m2 := mul_mem (mul_mem (inv_mem g1) m1) g1
  obtain ⟨y, hy, -⟩ := existsUnique_km_of_fixed rr r0 (mem_Fx_insert_Cs_iff.1 (fx _ m)).1
  obtain ⟨y', hy', -⟩ := existsUnique_km_of_fixed rr r0 (mem_Fx_insert_Cs_iff.1 (fx _ m2)).1
  have f : (g⁻¹ * s) (r 0) = r 0 := by rw [AlgEquiv.mul_apply, sr, (mem_Fx_insert_Cs_iff.1 (fx _ (inv_mem g1))).1]
  obtain ⟨b, hb, -⟩ := existsUnique_km_of_fixed rr r0 f
  have k1 := kummerCocycle_mul hb hy
  have k2 := km_mul_add (mem_Fx_insert_Cs_iff.1 (fx _ m2)).2 hy' hb
  rw [show g⁻¹ * (s * γ * s⁻¹) * g * (g⁻¹ * s) = g⁻¹ * s * γ by group] at k2
  have k3 := (existsUnique_km_of_fixed rr r0 (s := g⁻¹ * s * γ) (by rw [AlgEquiv.mul_apply, (mem_Fx_insert_Cs_iff.1 (fx _ m)).1, f])).unique k1 k2
  rw [add_comm, add_left_inj, map_mul, chi_eq_one_of_mem_fixing (A.mp.rc.2.2.1 (inv_mem g1)), one_mul] at k3
  have e1 := h3 V r w' pm rr γ ⟨m, trivial⟩ y e hy
  have e2 := h3 V r w' pm rr _ ⟨m2, trivial⟩ y' (by rw [mul_smul, ← g2, mul_smul, mul_smul, inv_smul_smul, mul_smul, e, g2, inv_smul_smul]) hy'
  rw [← k3, map_mul, mul_assoc (zC p _), ← e1, Function.comp_apply, A.mp.mul _ (mul_mem (inv_mem g1) m1) _ g1, A.mp.mul _ (inv_mem g1) _ m1, co_inv A.mp g1, (G.2 γ m).2.2, (cocycle_conj_eq₂ h trivial trivial).2.2] at e2
  simpa using e2
variable {r : ℕ} {x : Fin (r + 1) → Q} (r1 : 1 ≤ r) (fr : Fr p ⊤ x)
include r1 fr
end ProPGrothendieck.HyperbolicCurves
