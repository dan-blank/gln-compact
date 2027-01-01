import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TwoScaleZeros.ContinuityOfZeros
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.IteratedUltrafilter
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.PointLimits

namespace AbsoluteGrothendieck.W82.N2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {E : Type} [NontriviallyNormedField E] [CharZero E] [IsAlgClosed E] [Algebra k E]

theorem n2_big {b : Place k M} {ψ : M} (hψ : ψ ∉ b.1) {φ : ℕ → (M →ₐ[k] E)} {F : Filter ℕ}
    (h : ∀ a : M, b.1.valuation a < 1 ↔ Tendsto (fun N => ‖φ N a‖) F (𝓝 0)) (B : ℝ) : ∀ᶠ N in F, B < ‖φ N ψ‖ := by
  have h0 : ψ ≠ 0 := fun e => hψ (e ▸ zero_mem _)
  have h1 := (h ψ⁻¹).mp ((valuation_lt_one_iff_eq_zero_or_inv_notMem₅ _ _).mpr (Or.inr (by rwa [inv_inv])))
  have h2 : 0 < (|B| + 1)⁻¹ := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with N a
  rw [map_inv₀, norm_inv] at a
  have := (inv_lt_inv₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr h0)) (by positivity)).mp a
  linarith [le_abs_self B]

theorem n2_lim {b : Place k M} {ψ : M} (hψ : ∀ W : Place k M, W ≠ b → ψ ∈ W.1) (φ : ℕ → (M →ₐ[k] E))
    (𝒰 : Ultrafilter ℕ) (h : ∀ B : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), B < ‖φ N ψ‖) (a : M) :
    b.1.valuation a < 1 ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0) := by
  obtain ⟨O, hO⟩ := FunctionFieldLemmas.limitSetNonemptyStable_proof M E (fun N => (φ N : M →+* E)) 𝒰
  have hn : ψ ∉ O := fun h1 => by
    obtain ⟨B, hB⟩ := (hO ψ).1.mp h1
    obtain ⟨N, a1, a2⟩ := (hB.and (h B)).exists
    exact absurd a1 (not_le.mpr a2)
  let Q : Place k M := ⟨O, fun c => (hO _).1.mpr ⟨‖algebraMap k E c‖, Eventually.of_forall fun N => by
    rw [RingHom.coe_coe, AlgHom.commutes]⟩, fun h => hn (h ▸ trivial)⟩
  have hQ : Q = b := by_contra fun h => hn (hψ Q h)
  rw [← hQ]
  exact (hO a).2

open Classical in
theorem n2_two {n : ℕ} (g : Fin n → M) (θ : Fin n → E) (hθ : AlgebraicIndependent k θ) (J J1 : Set (Fin n))
    (hJ : J ⊆ J1) (b : Place k M) (η : ℕ → k) (hη0 : ∀ N, η N ≠ 0)
    (hη : Tendsto (fun N => ‖algebraMap k E (η N)‖) (hyperfilter ℕ) (𝓝 0)) (h0 : ∃ j ∈ J, g j ≠ 0)
    (hl : ∃ l, ∀ j ∈ J, b.1.valuation (g j) < b.1.valuation (g l)) {ψ : M} (hψ : ψ ∉ b.1) :
    ∃ φ : ℕ → ℕ → (M →ₐ[k] E),
      (∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ᶠ N' in (hyperfilter ℕ : Filter ℕ), φ N N' ∈
        HyperplanePointSet k (fun j => (if j ∈ J then 1 else if j ∈ J1 then η N else η N') • g j) θ) ∧
      ∀ B : ℝ, ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ᶠ N' in (hyperfilter ℕ : Filter ℕ), B < ‖φ N N' ψ‖ := by
  obtain ⟨j0, hj0, hg0⟩ := h0
  have hv : ∀ (c : k) (a : M), c ≠ 0 → b.1.valuation (c • a) = b.1.valuation a := fun c a hc => by
    rw [Algebra.smul_def, map_mul, valuation_eq_one_of_sub_const_lt_one b (a := algebraMap k M c) hc (by simp), one_mul]
  by_cases hA : ∃ l ∈ J1, ∀ j ∈ J, b.1.valuation (g j) < b.1.valuation (g l)
  · obtain ⟨l, l1, l2⟩ := hA
    obtain ⟨φ, a1, a2⟩ := hyperplanePointsTendToPlace_of_functionField k M E n (fun j => if j ∈ J1 then g j else 0) θ J b η
      (fun N j => if j ∈ J then 1 else η N) (hyperfilter ℕ) hθ ⟨j0, hj0, by rwa [if_pos (hJ hj0)]⟩
      ⟨l, fun e => (l2 l e).false, fun j hj => by rw [if_pos (hJ hj), if_pos l1]; exact l2 j hj⟩
      (fun N => ⟨hη0 N, fun j => ⟨fun e => if_pos e, fun e => if_neg e⟩⟩) hη
    have h1 := a1.mono fun N hN => n2_zero _ (fun j => if j ∈ J1 then 0 else g j) θ hθ
      (Function.ne_iff.mpr ⟨j0, by simpa [hj0, hJ hj0] using hg0⟩)
      (fun j => by by_cases e : j ∈ J1 <;> simp [e]) (φ N) hN ψ η (hyperfilter ℕ) hη0 hη
    have : Nonempty (ℕ → (M →ₐ[k] E)) := ⟨φ⟩
    obtain ⟨χ, hχ⟩ := h1.choice
    refine ⟨χ, hχ.mono fun N a => a.1.mono fun N' c => ?_, fun B => ?_⟩
    · convert c using 3 with j
      by_cases e1 : j ∈ J1
      · simp [e1]
      · simp [e1, show j ∉ J from fun e => e1 (hJ e)]
    · filter_upwards [hχ, n2_big hψ a2 B] with N a c
      exact a.2.norm.eventually (lt_mem_nhds c)
  · obtain ⟨l, l2⟩ := hl
    have l1 : l ∉ J1 := fun e => hA ⟨l, e, l2⟩
    push Not at hA
    choose φ a1 a2 using fun N => hyperplanePointsTendToPlace_of_functionField k M E n
      (fun j => (if j ∈ J then 1 else if j ∈ J1 then η N else 1) • g j) θ J1 b η
      (fun N j => if j ∈ J1 then 1 else η N) (hyperfilter ℕ) hθ ⟨j0, hJ hj0, by simpa [hj0] using hg0⟩
      ⟨l, l1, fun j hj => by
        rw [hv _ _ (by split_ifs <;> simp [hη0]), hv _ _ (by split_ifs <;> simp [hη0])]
        obtain ⟨j', e1, e2⟩ := hA j hj
        exact e2.trans_lt (l2 j' e1)⟩
      (fun N => ⟨hη0 N, fun j => ⟨fun e => if_pos e, fun e => if_neg e⟩⟩) hη
    refine ⟨φ, Eventually.of_forall fun N => (a1 N).mono fun N' c => ?_,
      fun B => Eventually.of_forall fun N => n2_big hψ (a2 N) B⟩
    convert c using 3 with j
    by_cases e1 : j ∈ J1
    · simp [e1]
    · simp [e1, show j ∉ J from fun e => e1 (hJ e)]
end

theorem n2_eta {n : ℕ} (G : GaussField₂ p n) : letI := gaussFieldAlgebraOverPadicAlgCl G
    Tendsto (fun N : ℕ => ‖algebraMap (Qb p) G.CC ((p : Qb p) ^ N)‖) (hyperfilter ℕ) (𝓝 0) := by
  simp only [map_pow, map_natCast, norm_pow, G.norm_p]
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_).mono_left Nat.hyperfilter_le_atTop
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

end
end AbsoluteGrothendieck.W82.N2
