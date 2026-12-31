import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.SimpleRoot
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {ι κ : Type} [Fintype ι] [Fintype κ] {r : ι → X.Au} {G : κ → X.Ω}
theorem eventually_lagrange_basis_near_delta {K : Type} [NormedField K] {γ : ι → K} (γ1 : γ.Injective) (k i : ι) : ∀ᶠ β : ι → K in 𝓝 γ, ‖∏ l ∈ Finset.univ.erase k, (β k - β l)⁻¹ * (γ i - β l) - if k = i then 1 else 0‖ < 1 := by
  have : ContinuousAt (fun β : ι → K => ∏ l ∈ Finset.univ.erase k, (β k - β l)⁻¹ * (γ i - β l)) γ := tendsto_finsetProd _ fun l m =>
    ContinuousAt.mul (f := fun β : ι → K => (β k - β l)⁻¹) (g := fun β : ι → K => γ i - β l) (ContinuousAt.inv₀ (by fun_prop) (sub_ne_zero.2 (γ1.ne (Finset.ne_of_mem_erase m).symm))) (continuousAt_const.sub (continuousAt_apply _ _))
  refine (this.sub continuousAt_const).norm.eventually_lt continuousAt_const ?_
  simp only [Pi.sub_apply]
  split_ifs with o
  · rw [← o, Finset.prod_eq_one fun l m => inv_mul_cancel₀ (sub_ne_zero.2 (γ1.ne (Finset.ne_of_mem_erase m).symm))]; simp
  · rw [Finset.prod_eq_zero (i := i) (by simp [Ne.symm o]) (by simp)]; simp
def gfP (r : ι → X.Au) (b : ι → X.Ω) (W : X.ValuationRings) (π : ι → ι) : Prop := π.Bijective ∧ ∀ j q, r q (b j) ∈ W ∧ ‖X.ev W (r q (b j)) - if π j = q then 1 else 0‖ < 1
theorem ev_inv_smul_eq_ev_apply {s : X.Au} (m : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) {f : X.Ω} (h : s f ∈ W) : X.ev (s⁻¹ • W) f = X.ev W (s f) := by
  rw [← ev_smul_apply_of_fixes_c v (mem_Fx_insert_Cs_iff.1 (inv_mem m)).2 h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
omit [Fintype ι] in
theorem exists_sheet_ev_eq_zero (p2 : p ≠ 2) (ht : Transcendental (Qb p) t) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) {b : ι → X.Ω} (b1 : ∀ j, ∀ s ∈ J, s (b j) = b j) {ρ : Qb p} (r0 : ρ ≠ 0)
    (h : ∀ W ∈ X.PP t (closedBall 0 ‖ρ‖), ∃ π, gfP r b W π) (j : ι) : ∃ V, X.ev V t = 0 ∧ PadicSimpsonCocycles.IsSheetOverDisc X t ∅ J V ρ (b j) := by
  have K : ∀ W ∈ X.PP t (closedBall 0 ‖ρ‖), ∃ q, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (b j) ∈ W ∧ ‖X.ev (s⁻¹ • W) (b j) - if (r q)⁻¹ * s ∈ J then 1 else 0‖ < 1 := fun W w => (h W w).elim fun π o => ⟨π j, fun s m => by
    obtain ⟨q, a, u⟩ := R.2 s m
    have e : s (b j) = r q (b j) := by conv_rhs => rw [← b1 j _ a, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rw [ev_inv_smul_eq_ev_apply m w.1 (e ▸ (o.2 j q).1), e, if_congr ⟨u _, fun c => c ▸ a⟩ rfl rfl]
    exact o.2 j q⟩
  have ex : ∀ z ∈ closedBall (0 : Qb p) ‖ρ‖, ∃ W ∈ X.PP t {z}, ‖X.ev W (b j) - 1‖ < 1 := fun z m => by
    obtain ⟨W, w⟩ := (((ev_holds₂ p X p2).2 t ht).2.1 z).1
    obtain ⟨q, o⟩ := K W (PP_mono (by simpa using m) w)
    exact ⟨_, smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 q)) w, by simpa using (o _ (R.1 q)).2⟩
  obtain ⟨V, ⟨v1, v2, v3⟩, v4⟩ := ex 0 (by simp)
  replace v3 : X.ev V t = 0 := v3
  refine ⟨V, v3, r0, ⟨⟨v1, v2, by simp⟩, v4⟩, b1 j, fun z m => ⟨id, (ex z (v3 ▸ m)).imp fun W w => ⟨⟨PP_mono (by simpa using m) w.1, w.2⟩, w.1.2.2⟩, fun W w => ?_⟩, fun s m W w w' => ?_⟩
  · obtain ⟨q, o⟩ := K W (PP_mono (by simpa [v3] using m) w)
    obtain ⟨a, c⟩ := o 1 (one_mem _)
    refine ⟨a, ?_⟩
    split_ifs at c
    exacts [.inr (by simpa using c), .inl (by simpa using c)]
  obtain ⟨q, o⟩ := K W (v3 ▸ w.1)
  have k : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (b j) → (r q)⁻¹ * s⁻¹ ∈ J := fun s m u => by_contra fun n => (one_le_norm_of_norm_sub_one_lt_one u.2).not_gt (by simpa [n] using (o _ (inv_mem m)).2)
  simpa using mul_mem (inv_mem (k s m w')) (k 1 (one_mem _) (by simpa using w))
variable {A : CurveWithCusps X} {B : Set (Qb p)}
end ProPGrothendieck.CurvesOverTowers
