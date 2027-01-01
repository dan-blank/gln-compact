import ArtinConjecture.SolubleLayers.BoundaryPoints.FlatBasic
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Generic
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Dense
import ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscHolomorphic
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Twisting
noncomputable section
namespace ArtinSoluble.D.Tests.MomentBoundaryValues
open Filter Topology P P.Disc IsUltrametricDist
open PadicHodge (Qp)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {C σ ι X A : Type} [NormedField C] [NormedAlgebra (Qp p) C] [Fintype σ]

section Tensor
variable [CommRing A] [Algebra (Qp p) A]

@[simp] theorem comp_tmul (φ : Module.Dual (Qp p) A) (a) (c : C) : P.comp φ (a ⊗ₜ c) = φ a • c := rfl

variable [Module.Finite (Qp p) A] (S : Subsemiring (X → C))

end Tensor

def Lat (y : ι → Qp p) : Prop :=
  ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ (∀ i, y i ∈ E) ∧ ∃ M, ∀ i, ‖y i‖ ≤ M

theorem Lat.comp {y : ι → Qp p} (h : Lat y) (f : X → ι) : Lat fun x => y (f x) :=
  let ⟨E, a, b, M, c⟩ := h; ⟨E, a, fun _ => b _, M, fun _ => c _⟩

theorem Lat.scale (B : Boundary p C) {y : ι → Qp p} (h : Lat y) : ∃ d : C, d ≠ 0 ∧ ∃ s : Finset C,
    (∀ c ∈ s, B.j.IsIntegralElem c) ∧ ∀ i, d * algebraMap _ C (y i) ∈ Subring.closure (Set.range B.j ∪ s) := by
  classical
  obtain ⟨E, _, mem, M, hM⟩ := h
  let V := Subalgebra.toSubmodule E.toSubalgebra
  have : FiniteDimensional ℚ_[p] V := ‹_›
  let b := Module.finBasis ℚ_[p] V
  obtain ⟨K, K0, hK⟩ := b.equivFunL.toContinuousLinearMap.bound
  have small (r : ℝ) : ∀ᶠ d : ℚ_[p] in 𝓝[≠] 0, ‖d‖ * r ≤ 1 :=
    nhdsWithin_le_nhds ((tendsto_norm_zero.mul_const r).eventually_le_const (by simp))
  obtain ⟨d, d0, d1, d2⟩ := (eventually_mem_nhdsWithin.and ((small (K * M)).and (eventually_all.2 fun k => small ‖b k‖))).exists
  refine ⟨algebraMap (Qp p) C (algebraMap ℚ_[p] _ (d * d)), by simpa using d0,
    Finset.univ.image fun k => algebraMap _ C (d • (b k).1),
    Finset.forall_mem_image.2 fun k _ => B.isIntegralElem_of_norm_le ((norm_smul _ _).trans_le (d2 k)), fun i => ?_⟩
  have e : ∑ k, b.equivFun ⟨y i, mem i⟩ k • (b k).1 = y i := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_equivFun ⟨y i, mem i⟩)
  rw [← e, map_sum, Finset.mul_sum]
  refine sum_mem fun k _ => ?_
  rw [← map_mul, ← Algebra.smul_def, smul_smul, mul_right_comm, mul_smul, Algebra.smul_def, map_mul]
  refine mul_mem (Subring.subset_closure (.inl (B.padicInt_mem ⟨_, ?_⟩))) (Subring.subset_closure (.inr (by simp)))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ k).trans ((hK ⟨y i, mem i⟩).trans
    (mul_le_mul_of_nonneg_left (hM i) K0.le))) (norm_nonneg _)).trans d1

variable (C) in
theorem iwasawa_map {y : Chars p σ → Qp p} (h : IsIwasawa y) :
    ∃ a : MvPowerSeries σ (Qp p), Lat (a.coeff ·) ∧ ∀ χ, algebraMap _ C (y χ) = ev (a.map (algebraMap _ C)) χ := by
  obtain ⟨a, E, _, mem, bd, rfl⟩ := h
  refine ⟨a, ⟨E, ‹_›, mem, bd⟩, fun χ => ?_⟩
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range (coord χ)) fun x _ => Algebra.IsIntegral.isIntegral x
  let E' := E ⊔ IntermediateField.adjoin ℚ_[p] (Set.range (coord χ))
  let V := Subalgebra.toSubmodule E'.toSubalgebra
  have : FiniteDimensional ℚ_[p] V := inferInstanceAs (FiniteDimensional ℚ_[p] E')
  have := FiniteDimensional.complete ℚ_[p] V
  have m (m) : a.coeff m * mon (Qp p) χ m ∈ E' := mul_mem (le_sup_left (a := E) (mem m))
    (prod_mem fun s _ => pow_mem (le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := coord χ) s))) _)
  have s : Summable fun m => a.coeff m * mon (Qp p) χ m :=
    (Summable.of_norm (f := fun k => (⟨_, m k⟩ : V)) (summable_norm bd χ)).map V.subtype continuous_subtype_val
  rw [ev_eq, ev_eq, s.map_tsum _ (continuous_algebraMap _ C)]
  simp [mon]

section BV
variable (B : Boundary p C) {f : ℕ} (τ₀ : ZMod f) (U : ZMod f → Set (Chars p σ))

def bv : Subsemiring (ZMod f × Chars p σ × ℕ → C) where
  carrier := {G | ∃ a : MvPowerSeries σ B.F, Bdd a ∧ ∀ τ, ∀ ξ ∈ U τ, (ev a ξ, fun n => G (τ, ξ, n)) ∈ BoundaryPointRing.takes B (ofType_le f τ₀ τ)}
  zero_mem' := ⟨0, ⟨0, by simp⟩, fun _ _ _ => by rw [ev_zero]; exact zero_mem _⟩
  one_mem' := ⟨1, ⟨1, fun m => by classical rw [MvPowerSeries.coeff_one]; split_ifs <;> simp⟩, fun _ _ _ => by rw [ev_one]; exact one_mem _⟩
  add_mem' := fun ⟨a, ⟨M, ha⟩, h⟩ ⟨b, ⟨N, hb⟩, k⟩ => ⟨a + b, ⟨M + N, fun m => norm_add_le_of_le (ha m) (hb m)⟩, fun τ ξ m => by
    rw [add_ev ⟨M, ha⟩ ⟨N, hb⟩]; exact add_mem (h τ ξ m) (k τ ξ m)⟩
  mul_mem' := fun ⟨a, ⟨M, ha⟩, h⟩ ⟨b, ⟨N, hb⟩, k⟩ => ⟨a * b, ⟨M * N, fun m => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (norm_mul_le_of_le (ha 0) (hb 0)))
      fun _ _ => norm_mul_le_of_le (ha _) (hb _)⟩, fun τ ξ m => by
    rw [mul_ev ⟨M, ha⟩ ⟨N, hb⟩]; exact mul_mem (h τ ξ m) (k τ ξ m)⟩

variable {B τ₀ U} in
theorem mem_boundaryValues {d : C} (d0 : d ≠ 0) {G : ZMod f × Chars p σ × ℕ → C} {a : MvPowerSeries σ B.F} (ha : Bdd a)
    (h : ∀ τ, ∀ ξ ∈ U τ, ∃ u, B.Takes atTop (ev a ξ) u ∧ ∀ᶠ n in ofType f τ₀ τ, u n = d * G (τ, ξ, n)) : G ∈ bv B τ₀ U := by
  obtain ⟨M, ha⟩ := ha
  refine ⟨algebraMap C B.F d⁻¹ • a, ⟨_, fun m => norm_mul_le_of_le le_rfl (ha m)⟩, fun τ ξ m => ?_⟩
  obtain ⟨u, t, e⟩ := h τ ξ m
  have := Subalgebra.smul_mem _ (BoundaryPointRing.mem_takes le_rfl t) d⁻¹
  rw [ev_smul, ← Algebra.smul_def]
  refine ⟨this.1, ?_⟩
  filter_upwards [ofType_le f τ₀ τ this.2, e] with n a b using Eq.trans a (by simp [b, d0])

theorem iwasawa_mem_boundaryValues (ℓ) {y : Chars p σ → Qp p} (h : IsIwasawa y) :
    (fun x => algebraMap _ C (y (B.θ ℓ x.2.2 * x.2.1))) ∈ bv B τ₀ U := by
  obtain ⟨a, l, e⟩ := iwasawa_map C h
  obtain ⟨d, d0, s, hs, m⟩ := l.scale B
  obtain ⟨b, hb, -⟩ := B.exists_tw ℓ s hs (d • a.map (algebraMap _ C)) m
  exact mem_boundaryValues d0 hb.1 fun τ ξ _ => ⟨_, hb.2 ξ, .of_forall fun n => by rw [ev_smul, e]⟩

end BV

variable {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {J : Finset (Marked p)} {Z : Zeta Y C} {𝒯 : Torus Y L} {τ : ZMod D.f}

local instance : BoundaryPointRing.IsInt p Y.O := ⟨Y.O_injective, Y.O_range⟩

local instance : Nonempty (Y.𝕋 →ₐ[Y.O] Y.O) := ⟨Y.origin, fun a => by simp [ArtinSoluble.R.Family.origin, Y.axis_O]⟩

end ArtinSoluble.D.Tests.MomentBoundaryValues
