import ZilberPink.Shimura.SpecialSubdomains.Statements
import ZilberPink.Shimura.HermitianDomains.KillingForm

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
namespace SubvarietyGenericStructure
open ShimuraZilberPink.L
variable {n : ℕ} {D : LieLatticeDatum} {U U' : RationalSubspace₃ D.n} {x y : CoordVector D.n ℝ} {γ : IntegralGL₃ D.n}

theorem mem_pts_of_mem_domain (hx : x ∈ D.X) : x ∈ pts D.L := connectedComponentIn_subset _ _ hx
theorem intCast_mulVec₂ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : CoordVector n ℤ) : cz (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ cz a := by
  funext i; simp [cz, mulVec, dotProduct]
theorem killingForm_cq_eq_ratCast (a b : CoordVector D.n ℚ) : cq a ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ cq b = ((a ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [cq, killingFormMatrix, mulVec, dotProduct]
theorem ratCast_mem_realSpan {V : RationalSubspace₃ n} {a : CoordVector n ℚ} (h : a ∈ V) : cq a ∈ rs V := Submodule.subset_span ⟨a, h, rfl⟩
theorem map_mem_of_mem_realSpan₂ {V : RationalSubspace₃ n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : CoordVector n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (cq a) ∈ W) {v : CoordVector n ℝ} (hv : v ∈ rs V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) hv
theorem ad_mulVec_mem_realSpan_of_normalises (h : D.Nor U y) {v : CoordVector D.n ℝ} (hv : v ∈ rs U) : ad D.L ℝ y *ᵥ v ∈ rs U :=
  map_mem_of_mem_realSpan₂ (ad D.L ℝ y).mulVecLin _ h.2.2 hv
theorem involution_mulVec_mem_realSpan (h : D.Nor U y) {v : CoordVector D.n ℝ} (hv : v ∈ rs U) : tht D.L y *ᵥ v ∈ rs U := by
  rw [tht, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem hv (Submodule.smul_mem _ _ (ad_mulVec_mem_realSpan_of_normalises h (ad_mulVec_mem_realSpan_of_normalises h hv)))
theorem maj_eq_neg_killingForm_involution (u v : CoordVector D.n ℝ) : u ⬝ᵥ D.maj y *ᵥ v = -(u ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ tht D.L y *ᵥ v) := by
  rw [LieLatticeDatum.maj, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem maj_posDef_of_mem_X (h : y ∈ D.X) : (D.maj y).PosDef := (mem_pts_of_mem_domain h).2
theorem nondeg (h : D.Nor U y) {w : CoordVector D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (maj_posDef_of_mem_X h.1).dotProduct_mulVec_pos (x := cq w) fun e => ne (funext fun i => by simpa [cq] using congrFun e i)
  have z := map_mem_of_mem_realSpan₂ (Matrix.toLinearMap₂' ℝ (killingFormMatrix D.L ℝ) (cq w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', killingForm_cq_eq_ratCast, o a ha]; simp) (involution_mulVec_mem_realSpan h (ratCast_mem_realSpan hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, maj_eq_neg_killingForm_involution, z, neg_zero] at p
  exact p.false
end SubvarietyGenericStructure

end ShimuraZilberPink
