import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Topology Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {v v' : AbsoluteValue F ℝ} {D : Derivation k F F} {s t : ℕ → F} {a b X Z β γ : F}
theorem adjoin_simple_induction_linear_factors₂ [IsAlgClosed k] (P : F → Prop) (c : ∀ c, P (algebraMap k F c)) (l : ∀ c, P (X - algebraMap k F c)) (m : ∀ a b, P a → P b → P (a * b))
    (i : ∀ a, P a → P a⁻¹) (ha : a ∈ k⟮X⟯) : P a := by
  have H : ∀ g : k[X], P (aeval X g) := fun g => by
    refine Submonoid.closure_induction (motive := fun g _ => P (aeval X g)) ?_ (by simpa using c 1) (fun a b _ _ h g => by simpa using m _ _ h g) (IsAlgClosed.splits g)
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · simpa using c a
    · simpa using l (-a)
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).1 ha
  rw [div_eq_mul_inv]; exact m _ _ (H r) (i _ (H s))
theorem abv_deriv_le_abv_mul_abv_deriv [IsAlgClosed k] (hv : IsNonarchimedean v) (hG : ∀ c, 1 ≤ v (X - algebraMap k F c)) (m : a ∈ k⟮X⟯) : v (D a) ≤ v a * v (D X) := by
  refine adjoin_simple_induction_linear_factors₂ (fun a => v (D a) ≤ v a * v (D X)) (fun c => by simp; positivity) (fun c => ?_) (fun a b h g => ?_) (fun a h => ?_) m
  · simpa using le_mul_of_one_le_left (v.nonneg _) (hG c)
  · rw [D.leibniz]
    refine (hv _ _).trans (max_le ?_ ?_) <;> simp only [smul_eq_mul, map_mul] <;> nlinarith [v.nonneg a, v.nonneg b]
  · by_cases a0 : a = 0
    · simp [a0]
    have := v.pos a0
    rw [D.leibniz_inv, smul_eq_mul, map_mul, v.map_neg, map_pow, map_inv₀]
    calc _ ≤ (v a)⁻¹ ^ 2 * (v a * v (D X)) := by gcongr
      _ = _ := by field_simp
end
end ProPGrothendieck.CurveTowers.U
