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

theorem Tree.finite_Γv {C : Set (G ℓ)} (c : IsCompact C) (n g g') : {γ ∈ Γv ℓ n | g * γ * g'⁻¹ ∈ C}.Finite := ((card_le_alt c n).choose_spec g g').1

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

theorem alt_le_of_fixed {C : Set (G ℓ)} (c : IsCompact C) :
    ∃ Y, ∀ p g, ∀ γ ∈ K ℓ p, g * rat γ * g⁻¹ ∈ C → ¬IsSquare (γ.1.1.trace ^ 2 - 4 * γ.1.1.det) → alt g ≤ Y := by
  obtain ⟨Y, h⟩ := isSquare_of_alt c
  refine ⟨Y * ℓ ^ 1, fun p g γ m k n => le_of_not_gt fun l => n (h g γ 1 k ?_ l)⟩
  obtain ⟨a, b, c, d⟩ := Tree.mem_K.1 m
  have l := (one_lt_ell (ℓ := ℓ)).le
  simp only [← norm_ratCast, Fin.forall_fin_two, pow_one]
  exact ⟨⟨a.trans l, b.trans (by cases p <;> simp [l])⟩, ((le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ l)).trans c).trans l, d.trans l⟩

theorem eventually_free {C : Set (G ℓ)} (c : IsCompact C) : ∀ᶠ x in far (𝔾 ℓ) Z.Pt, ∀ u ∈ C, u • x = x → u = 1 := by
  obtain ⟨Y, h⟩ := alt_le_of_fixed c
  obtain ⟨D, d, k⟩ := exists_compact_alt (ℓ := ℓ) Y
  have f (t : G ℓ) : {z : Z | ∃ γ, rat γ = t ∧ t ≠ 1 ∧ γ • z = z}.Finite := not_infinite.1 fun i => by
    obtain ⟨-, γ, rfl, n, -⟩ := i.nonempty
    exact i (((finite_fixed n).preimage Subtype.val_injective.injOn).subset fun z ⟨δ, a, _, b⟩ =>
      ⟨InvariantVertexPoints.mem_𝔥 z, (smul_eq_of_rat_eq a.symm _).trans (congrArg Subtype.val b)⟩)
  refine ⟨D, _, d, (finite_iUnion fun p : Bool => (Tree.finite_Γv ((d.inv.mul c).mul d) p.toInt 1 1).biUnion fun t _ => f t).image (pt 1), fun x n => ?_⟩
  obtain ⟨u, m, e, n⟩ : ∃ u ∈ C, u • x = x ∧ u ≠ 1 := by simpa using n
  obtain ⟨p, g, z, a, rfl⟩ := Tree.exists_pt_above x
  obtain ⟨γ, s, rfl⟩ := Tree.smul_pt_eq.1 e
  have v := (Tree.mem_K_of_smul a a s).2
  replace n : rat γ ≠ 1 := by simpa using n
  obtain ⟨_, w, k⟩ := k g (h p g γ v m (mt (rat_eq_one_of_isSquare (InvariantVertexPoints.mem_𝔥 z) (congrArg Subtype.val s)) n))
  obtain ⟨δ, o, rfl⟩ := Γe_le p w
  refine ⟨_, k, _, ⟨δ⁻¹ • z, mem_iUnion.2 ⟨p, mem_iUnion₂.2 ⟨rat (δ⁻¹ * γ * δ), ⟨rat_mem_Γv.2 (mul_mem (mul_mem (inv_mem o) v) o), ?_⟩, _, rfl, ?_, ?_⟩⟩, rfl⟩, ?_⟩
  · simpa [mul_assoc] using mul_mem_mul (mul_mem_mul (inv_mem_inv.2 k) m) k
  · simpa [mul_assoc, inv_mul_eq_one]
  · simp [mul_smul, s]
  · simp [pt_mul]

theorem InvariantVertexPoints.faithful (Z : InvariantVertexPoints ℓ) : FaithfulSMul (G ℓ) Z.Pt := faithfulSMul_iff.2 fun u h =>
  let ⟨x, k⟩ := (eventually_free (Z := Z) (isCompact_singleton (x := u))).exists
  k u rfl (h x)

def flat (E : Divisor (𝔾 ℓ) Z.Pt) (p : Bool) (g : G ℓ) : ℝ := ∑ᶠ z ∈ {z : Z | z.1 ∈ above ℓ p}, E (pt g z)

end Maass.Lamination
