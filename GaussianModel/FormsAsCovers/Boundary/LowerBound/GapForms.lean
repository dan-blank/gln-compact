import GaussianModel.AllRanks.Chain.Blocks.InitialSegment
import GaussianModel.AllRanks.Chain.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Filter Topology Set Real Module BallForms
open Matrix hiding vec exp_neg vec_add vec_smul
variable {n j : ℕ}

structure HasForms (γ : Graph (Fin n)) (b : BlurredBall n j) (c : ℝ) : Prop where
  pos : 0 < c
  ball (r : ℝ) : γ.ball r = ENNReal.ofReal c • (b.flow r).measure
  sheet (r : ℝ) : ∫⁻ z in sheet γ.H, .ofReal (weight γ.m r (arg z)) ∂γ.μ = .ofReal c
  atoms : ∃ X : (Fin j → ℝ) →ₗ[ℝ] Euc (Fin γ.ℓ ⊕ Fin n), (∀ s, (part .inr (X s)).ofLp = b.g *ᵥ s) ∧
    (∀ s, ∀ w ∈ realPart γ.H, ‖part .inl (X s + w)‖ ^ 2 = b.quad s + ‖part .inl w‖ ^ 2) ∧ ∀ z ∈ γ.H, ∃ s, real z - X s ∈ realPart γ.H
  blur (ξ : Fin n → ℝ) : ∃ w ∈ realPart γ.H, (part .inr w).ofLp = b.q' *ᵥ ξ ∧ ‖part .inl w‖ ^ 2 = ξ ⬝ᵥ b.q' *ᵥ ξ

def Weak (b : BlurredBall n j) (κ : ℝ) : Prop := ∀ s ξ, b.g *ᵥ s = b.q' *ᵥ ξ → b.quad s ≤ κ ^ 2 * (ξ ⬝ᵥ b.q' *ᵥ ξ)

theorem Weak.flow {b : BlurredBall n j} {κ} (h : Weak b κ) (a) : Weak (b.flow a) κ := fun s ξ e => by
  rw [SmoothedBallAction.quad_flow]
  grw [h s (exp (2 * a) • ξ) (e.trans (by rw [mulVec_smul]; exact smul_mulVec ..))]
  simp only [BlurredBall.flow, BallForms.flow, mulVec_smul, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, neg_mul, exp_neg]
  exact le_of_eq (by field_simp)

theorem Weak.exists_map {b : BlurredBall n j} {κ} (h : Weak b κ) (g : GL (Fin n) 𝔸) (z : b.q' ≠ 0) :
    ∃ b' : BlurredBall n j, b'.q' ≠ 0 ∧ Weak b' κ ∧ ∀ a, (b'.flow a).measure = (b.flow a).measure.map (g.1 *ᵥ ·) := by
  let f := (finiteGL g).1.mulVecLin.restrictScalars ℚ ∘ₗ b.fin
  let Λ := ((lattice (Fin n) 1).comap f.toAddMonoidHom).toIntSubmodule
  have : Λ.IsLattice ℚ := by
    refine ⟨?_, eq_top_iff.2 fun t _ => ?_⟩
    · obtain ⟨N, h⟩ := (eventually_subset_lattice ((isCompact_lattice (q := 1)).image (continuous_const.matrix_mulVec continuous_id : Continuous ((finiteGL g)⁻¹.1 *ᵥ ·)))).exists
      refine (Submodule.fg_range ((N : ℚ)⁻¹ • (Algebra.linearMap ℤ ℚ).compLeft (Fin j))).of_le fun t m => ?_
      exact (b.fin_mem_lattice.1 (h _ ⟨(finiteGL g).1 *ᵥ b.fin t, m, by simp only [id, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩)).imp fun _ => Eq.symm
    obtain ⟨N, o, h⟩ := (divisible_ne_zero.and (eventually_mem_lattice (f t))).exists
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 o)).1 <| Submodule.subset_span <|
      show f _ ∈ lattice _ 1 by simpa [o] using smul_mem_lattice N h
  let B : Module.Basis (Fin j) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ (by simpa using Submodule.IsLattice.finrank_of_pi ℚ Λ)
  let e := (B.extendOfIsLattice ℚ).equivFun.symm
  have E (t) : e t = ∑ i, t i • (B i).1 := by simp [e]
  let gf : Matrix (Fin n) (Fin j) Zhat := .of fun i k => ⟨f (B k) i, mem_lattice_one.1 (B k).2 i⟩
  have F (t) : gf.map Zhat.subtype *ᵥ ratToFinite t = f (e t) := by
    rw [E, map_sum]; simp only [map_smul]; ext i; simp [gf, mulVec, dotProduct, Algebra.smul_def, mul_comm]
  obtain ⟨γ, G⟩ : ∃ γ : GL (Fin j) ℝ, ∀ t, (γ.1 *ᵥ fun i => (t i : ℚ)) = fun i => (e t i : ℝ) :=
    ⟨GeneralLinearGroup.map (Rat.castHom ℝ) ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, by simp [← LinearMap.toMatrix'_comp],
      by simp [← LinearMap.toMatrix'_comp]⟩, fun t => funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [LinearMap.toMatrix'_mulVec]; rfl)⟩
  have Q (t) : t ⬝ᵥ (γ.1ᵀ * b.q * γ.1) *ᵥ t = b.quad (γ.1 *ᵥ t) := by rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  have q : (γ.1ᵀ * b.q * γ.1).PosSemidef := by simpa using b.q_nonneg.conjTranspose_mul_mul_same γ.1
  let A := b.toBallForms.act (realGL g)
  refine ⟨⟨⟨A.g * γ.1, _, A.q', b.rank_le, q, A.q'_nonneg, (BallForms.posDef_add_gram_iff q).2 fun t x y => ?_⟩, gf, Blocks.exists_left_inverse gf fun t m => ?_⟩,
    ?_, fun s ξ e => ?weak, SmoothedBallAction.map_measure_eq g e.toEquiv rfl (fun t => (Q _).trans (congrArg b.quad (G t))) (fun t => ?_) F⟩
  case weak =>
    have k : A.q' *ᵥ ξ = (realGL g).1 *ᵥ b.q' *ᵥ (realGL g).1ᵀ *ᵥ ξ := by simp only [mulVec_mulVec, ← mul_assoc]; rfl
    refine (Q s).trans_le ((h _ _ (mulVec_injective_of_isUnit (realGL g).isUnit (.trans (by simp only [mulVec_mulVec, ← Matrix.mul_assoc]; rfl) (e.trans k)))).trans_eq ?_)
    dsimp only; rw [k, dotProduct_mulVec ξ, mulVec_transpose]
  · exact mulVec_injective_of_isUnit γ.isUnit ((A.eq_zero_of_quad ((Q t).symm.trans x) (by rwa [mulVec_mulVec])).trans (mulVec_zero _).symm)
  · rw [F] at m
    refine ⟨B.repr ⟨e t, m⟩, e.injective ((congrArg Subtype.val (B.sum_repr ⟨e t, m⟩)).symm.trans ?_)⟩
    refine .trans ?_ (E _).symm; simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  · exact fun o => z ((realGL g).isUnit.mul_right_eq_zero.1 (((isUnit_transpose _).2 (realGL g).isUnit).mul_left_eq_zero.1 o))
  · rw [← mulVec_mulVec, G, mulVec_mulVec]; rfl

theorem Weak.smul {c : Chain n} {b : BlurredBall n j} {κ} (h : Weak b κ) (B : c.IsSmoothedChain b) (g : GL (Fin n) 𝔸) :
    ∃ b' : BlurredBall n j, (g • c).IsSmoothedChain b' ∧ Weak b' κ := by
  obtain ⟨ρ, B, -⟩ := B.2
  obtain ⟨b', z, weak, e⟩ := h.exists_map g B.ne_zero
  suffices (g • c).Blurs b' c.z ρ from have ⟨_, a⟩ := this.exists_centred; ⟨_, a.isBlurred, weak.flow _⟩
  refine ⟨B.pos, z, B.mono, B.lower, fun t t' φ => ?_, fun s m t t' => Radii.ae_move g one_pos (B.carried s m t t')⟩
  have := (c.carries_smul g).upto_eq
  simp only [OrderIso.refl_apply] at this
  simp only [e, integral_map_mulVec, ← B.upto_sub, this, sub_sub_sub_cancel_right]

end FormsAsCovers.Boundary.Lower
