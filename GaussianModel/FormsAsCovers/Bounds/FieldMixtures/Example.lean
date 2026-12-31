import GaussianModel.FormsAsCovers.Bounds.FieldMixtures.EigenvalueGenerators

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety Hall
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)

variable {K R E V ι : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E] {C : Type*} [Category C] [Abelian C] [SemiLength C] {X : C} {Y : Pads K E}
  {S Q : Set Site} {deg : V → Val E → ℝ}

theorem exact_of_split {x x' y : X ⟶ X} (h : x ≫ x' ≫ x = x) (c : x ≫ y = y ≫ x) (c' : x' ≫ y = y ≫ x') : RightExact x y ∧ LeftExact x y := by
  have a := RamanujanBound.rank_frobenius x y (cokernel.π x)
  have b := RamanujanBound.rank_frobenius (kernel.ι x) y x
  have p := RamanujanBound.rank_add_le (x' ≫ y ≫ x) ((y ≫ cokernel.π x) ≫ cokernel.desc x (𝟙 X - x' ≫ x) (by simp [h]))
  have q := RamanujanBound.rank_add_le ((y ≫ x) ≫ x') (kernel.lift x (𝟙 X - x ≫ x') (by simp [h]) ≫ kernel.ι x ≫ y)
  replace p := p.trans (add_le_add (RamanujanBound.rank_comp_le_right ..) (RamanujanBound.rank_comp_le_left ..))
  replace q := q.trans (add_le_add (RamanujanBound.rank_comp_le_left ..) (RamanujanBound.rank_comp_le_right ..))
  simp [reassoc_of% c'] at p
  simp [c', reassoc_of% c] at q
  simp only [c, reassoc_of% c, cokernel.condition, comp_zero, RamanujanBound.rank_zero] at a
  rw [← c, kernel.condition_assoc, zero_comp, RamanujanBound.rank_zero, c] at b
  rw [RightExact, LeftExact, rank_desc, rank_lift]; constructor <;> linarith

@[simps] def Words.ofField (j : K →ₒ R) : Words K R := ⟨j.toRingHom, j.map_smul', fun t => ⟨∅, fun g T c _ fix => by
  obtain ⟨x, h⟩ := Set.countable_iff_exists_subset_range.1 t.countable_toSet
  obtain ⟨θ, u, o, e⟩ := OpField.swaps g T x c fix
  exact ⟨θ, u, o, fun _ m => (h m).elim fun n k => k ▸ e n⟩⟩⟩

variable (ρ : R →+* End X)

theorem exact_field {x y : R} (d : x ⫫ y) : RightExact (act ρ x) (act ρ y) ∧ LeftExact (act ρ x) (act ρ y) := by
  obtain ⟨x', h⟩ := OpField.regular x
  obtain ⟨g, e, d'⟩ := d.exists_copy x'
  replace h : x * g • x' * x = x := by simpa only [smul_mul', e] using congrArg (g • ·) h
  exact exact_of_split (x' := act ρ (g • x')) (by simp [h]) (commute_map ρ d.symm).eq (commute_map ρ d'.symm).eq

end FormsAsCovers.Bound.Field
