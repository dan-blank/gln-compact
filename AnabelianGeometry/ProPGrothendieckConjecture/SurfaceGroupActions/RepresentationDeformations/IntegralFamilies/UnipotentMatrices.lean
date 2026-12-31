import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V : Type} [Group V] [TopologicalSpace V]
theorem triangular_matrix_identities {R : Type} [CommRing R] (x y s t : R) : !![1 + x, s; 0, 1] * !![1 + y, t; 0, 1] = !![1, -y * s + x * t; 0, 1] * !![1 + y, t; 0, 1] * !![1 + x, s; 0, 1] ∧
    !![1, s + t; 0, 1] = !![1, s; 0, 1] * !![1, t; 0, 1] ∧ !![1 + x, s; 0, 1] - 1 = !![x, s; 0, 0] := by
  refine ⟨?_, by simp [add_comm], by ext k l; fin_cases k <;> fin_cases l <;> simp⟩
  ext k l
  fin_cases k <;> fin_cases l <;> simp <;> ring
theorem triangular_mul_entries {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (b : B 1 0 = 0 ∧ B 1 1 = 1) :
    (A * B) 0 0 = A 0 0 * B 0 0 ∧ (A * B) 0 1 = A 0 1 + A 0 0 * B 0 1 ∧ (A 1 0 = 0 ∧ A 1 1 = 1 → (A * B) 1 0 = 0 ∧ (A * B) 1 1 = 1) := by
  simp +contextual [mul_apply, b, add_comm]
theorem triangular_generators_entries {R : Type} [CommRing R] (x s : Fin g ⊕ Fin g → R) (h : ∀ i, IsUnit (1 + x i)) (h2 : ∑ i, (-x (.inr i) * s (.inl i) + x (.inl i) * s (.inr i)) = 0)
    {P : R → R → Prop} (h3 : ∀ i, P (1 + x i) (x i) ∧ P (s i) (s i) ∧ P 0 0 ∧ P 1 0) : ∃ α β : Fin g → GL (Fin 2) R, rel α β = 1 ∧ ∀ i, (∀ k l, P ((Sum.elim α β i).1 k l)
      (((Sum.elim α β i).1 - 1) k l)) ∧ ∀ A, A = (Sum.elim α β i).1 → A 0 0 = 1 + x i ∧ A 0 1 = s i ∧ A 1 0 = 0 ∧ A 1 1 = 1 := by
  obtain ⟨m, m1⟩ : ∃ m : _ → GL (Fin 2) R, ∀ i, (m i).1 = !![1 + x i, s i; 0, 1] := ⟨fun i => .mk'' !![1 + x i, s i; 0, 1] (by simp [h]), fun _ => rfl⟩
  obtain ⟨u, u1⟩ : ∃ u : Multiplicative R →* GL (Fin 2) R, ∀ t, (u t).1 = !![1, t.toAdd; 0, 1] :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun t => !![1, t.toAdd; 0, 1], one_fin_two.symm⟩, fun _ _ => (triangular_matrix_identities 0 0 _ _).2.1⟩, fun _ => rfl⟩
  refine ⟨m ∘ .inl, m ∘ .inr, ?_, fun i => ?_⟩
  · rw [← map_one u, ← ofAdd_zero, ← h2, ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn, rel]
    congr 2; funext i
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    simp only [Function.comp, Units.val_mul, m1, u1]
    exact (triangular_matrix_identities _ _ _ _).1
  rw [Sum.elim_comp_inl_inr, m1, (triangular_matrix_identities _ 0 _ 0).2.2]
  exact ⟨by simpa [Fin.forall_fin_two, and_assoc] using h3 i, by rintro _ rfl; simp⟩
end ProPGrothendieck.SurfaceGroupOuterActions.M
