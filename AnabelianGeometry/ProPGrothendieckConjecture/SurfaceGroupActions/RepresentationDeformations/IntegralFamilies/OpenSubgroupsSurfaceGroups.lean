import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.Assembly

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem isProPSurfaceGroup_of_isOpen_subgroup (Y : Fr p) (V : Subgroup Y.Q) (o : IsOpen (V : Set Y.Q)) : ProP p V ∧ ∃ (n : ℕ) (a b : Fin n → V), IsProPSurfaceGroup p a b := by
  have h : OpenImageReduction.IsProSigmaWithOddPrime p {p} Y.Q := ⟨Y.odd, rfl, fun U _ u v => let ⟨_, e⟩ := Y.pro U.toSubgroup U.isOpen U.isNormal'
    (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))⟩
  have := OpenImageReduction.compactSpace_open_subgroup o
  refine ⟨fun N a b => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (have := N.quotient_finite_of_isOpen a; Subgroup.index_ne_zero_of_finite)
    ((OpenImageReduction.sf p _ _ h V o).1.2.2 ⟨⟨N, a⟩, b⟩ _)⟩, ?_⟩
  obtain ⟨n, a, b, s, -⟩ := OpenImageReduction.sc p {p} ℚ ℚ Y.Q Y.Q (.id _) 1 ⟨h, continuous_id, fun _ _ => id, Subgroup.ext fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩ _ Y.a Y.b V ⟨Y.sf.1, Y.sf.2.1, fun G _ _ c =>
    Y.sf.2.2 G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _)))⟩ o
  exact ⟨n, a, b, ProSigmaSurfaceGroups.sf_of_sfS h.2.1 s⟩
theorem dl_map_coe_subgroup {Q A : Type} [Group Q] [AddGroup A] (V : Subgroup Q) (f : Q → A) (l : List V) : (∀ y : V, IteratedDifference₂ (l.map (↑)) f y = IteratedDifference₂ l (fun v => f v) y) ∧
    ((∀ x ∉ V, f x = 0) → ∀ x ∉ V, IteratedDifference₂ (l.map (↑)) f x = 0) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, id⟩
  | cons a l h => exact ⟨fun y => congrArg₂ (· - ·) (h.1 (a * y)) (h.1 y), fun u x n =>
      sub_eq_zero.2 ((h.2 u _ fun m => n ((V.mul_mem_cancel_left a.2).1 m)).trans (h.2 u x n).symm)⟩
theorem finsupp_sum_mul_leibniz_of_mem_span {V C : Type} [Field C] (l : V →₀ C) (o : V) {S : Set (V → C)} (h : ∀ f k, f ∈ S → k ∈ S → (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y)
    {f k} (a : f ∈ Submodule.span C S) (b : k ∈ Submodule.span C S) : (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y := by
  refine Submodule.span_induction₂ (p := fun f k _ _ => (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y)
    h (by simp) (by simp) (fun _ _ _ _ _ _ x y => ?_) (fun _ _ _ _ _ _ x y => ?_) (fun r _ _ _ _ x => ?_) (fun r _ _ _ _ x => ?_) a b
  · simp only [Pi.add_apply, add_mul, mul_add, Finsupp.sum_add]; linear_combination x + y
  · simp only [Pi.add_apply, mul_add, Finsupp.sum_add, x, y]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
end ProPGrothendieck.SurfaceGroupOuterActions.M
