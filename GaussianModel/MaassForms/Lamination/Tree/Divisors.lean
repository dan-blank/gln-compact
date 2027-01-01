import GaussianModel.MaassForms.Lamination.Tree.ModularCurvePoints
import GaussianModel.MaassForms.Lamination.Tree.FixedPoints
import GaussianModel.MaassForms.Adelic.HaarMeasure
import GaussianModel.MaassForms.Curve.Divisor
noncomputable section
namespace Maass.Lamination
open Adelic Set Filter Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : InvariantVertexPoints ℓ}

instance locallyFree_group : LocallyFree (𝔾 ℓ) (G ℓ) := ⟨.of_forall fun g x h => by simpa using h⟩

theorem Tree.exists_pt_above (x : Z.Pt) : ∃ p g, ∃ z : Z, z.1 ∈ above ℓ p ∧ pt g z = x := by
  obtain ⟨g, z, rfl⟩ := exists_pt x
  obtain ⟨p, γ, h⟩ := exists_smul_mem_above.2 (Z.vertex z.2)
  exact ⟨p, g * rat γ⁻¹, γ • z, h, by rw [pt_mul, inv_smul_smul]⟩

theorem Tree.smul_pt_eq {u g g' : G ℓ} {y x : Z} : u • pt g' x = pt g y ↔ ∃ γ, γ • x = y ∧ g * rat γ * g'⁻¹ = u := by
  rw [smul_pt, eq_comm, pt_eq_pt]; simp only [mul_inv_eq_iff_eq_mul]; grind

theorem Tree.mem_K_of_smul {p q} {γ : RationalGLUnitDet ℓ} {x y : Z} (h : x.1 ∈ above ℓ p) (k : y.1 ∈ above ℓ q) (e : γ • x = y) : p = q ∧ γ ∈ K ℓ p :=
  (smul_mem_above h).1 (by subst e; exact k)

theorem InvariantVertexPoints.locallyFree (Z : InvariantVertexPoints ℓ) : LocallyFree (𝔾 ℓ) Z.Pt := ⟨eventually_ratio.mono fun u h x e => by
  obtain ⟨p, g, z, m, rfl⟩ := Tree.exists_pt_above x
  obtain ⟨γ, k, rfl⟩ := Tree.smul_pt_eq.1 e
  simp [rat_eq_one_of_ratio (InvariantVertexPoints.mem_𝔥 z) (congrArg Subtype.val k) (h g γ (norm_ratio_le (γ := 1) (by simpa using (Tree.mem_K_of_smul m m k).2)) rfl)]⟩

theorem Tree.alt_le_mul_Γv {C : Set (G ℓ)} (c : IsCompact C) (p : Bool) : ∃ Y, ∀ g ∈ C, ∀ γ ∈ Γv ℓ p.toInt, alt (g * γ) ≤ Y := by
  obtain ⟨Y, h⟩ := (c.mul (finite_range fun e => rat (turn p e)).isCompact).bddAbove_image continuous_alt.continuousOn
  refine ⟨Y, fun g m γ k => ?_⟩
  obtain ⟨e, k, -⟩ := existsUnique_adjacentEdgeMatrix k
  exact h ⟨_, mul_mem_mul m (mem_range_self e), by rw [← alt_mul _ (Γe_le false k)]; simp [turn, mul_assoc]⟩

theorem Tree.exists_lt_alt (Y : ℝ) : ∃ g : G ℓ, Y < alt g := by
  obtain ⟨r, e⟩ := MulAction.exists_smul_eq (Matrix.SpecialLinearGroup (Fin 2) ℝ) UpperHalfPlane.I ⟨⟨0, max 1 (Y + 1)⟩, by simp⟩
  exact ⟨1 * real r⁻¹, by rw [alt_real (one_mem _)] <;> simp [e, UpperHalfPlane.im]⟩

theorem InvariantVertexPoints.isPoints (Z : InvariantVertexPoints ℓ) : Points (𝔾 ℓ) Z.Pt where
  toLocallyFree := Z.locallyFree
  nonempty := Z.nonempty.to_subtype.map (pt 1)
  unbounded x h := by
    have := Z.locallyFree
    obtain ⟨p, g, z, m, rfl⟩ := Tree.exists_pt_above x
    obtain ⟨C, c, l⟩ := exists_compact_of_far h (pt 1 z)
    obtain ⟨Y, b⟩ := Tree.alt_le_mul_Γv c p
    obtain ⟨u, a⟩ := Tree.exists_lt_alt (ℓ := ℓ) Y
    obtain ⟨v, k, e⟩ := l (a := pt u z) ⟨⟨u, by simp⟩, not_not.2 ⟨u * g⁻¹, by simp⟩⟩
    obtain ⟨γ, rfl, s⟩ := pt_eq_pt.1 e
    exact a.not_ge (b _ (by simpa) _ (rat_mem_Γv.2 (Tree.mem_K_of_smul m m s.symm).2))

instance InvariantVertexPoints.points (Z : InvariantVertexPoints ℓ) : Points (𝔾 ℓ) Z.Pt := Z.isPoints

end Maass.Lamination
