import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.IteratedProduct

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
  {N : Type*} [Category N] [Preadditive N] [HasZeroObject N] [HasShift N ℤ] [∀ n : ℤ, (shiftFunctor N n).Additive] [Pretriangulated N]
  (F : D ⥤ V) [F.CommShift ℤ] [F.IsTriangulated] (G : M ⥤ N) [G.CommShift ℤ] [G.IsTriangulated] {k : Constants} {C : ℝ}

variable [IsTriangulated D] [IsTriangulated V] [IsTriangulated M] [IsTriangulated N]

theorem isComplete_comap [F.IsEquivalence] {σ : Stability V} (h : IsComplete σ) : IsComplete (σ.comap F) := by
  have c {A B : D} (f : A ⟶ B) δ : ConeLE (σ.comap F).mass f δ ↔ ConeLE σ.mass (F.map f) δ := by
    obtain ⟨_, _, t⟩ := IsTri.cone f
    rw [(σ.comap F).isNorm.coneLE_iff t, σ.isNorm.coneLE_iff (t.map F), σ.mass_comap]
  refine ⟨(σ.comap F).isNorm, fun A f δ b s u => ?_, fun A f δ b s u => ?_⟩
  · obtain ⟨L, i, w, l, d⟩ := h.colimit (fun n => F.obj (A n)) (fun n => F.map (f n)) b s fun n => (c ..).1 (u n)
    have e := F.objObjPreimageIso L
    refine ⟨_, fun n => F.preimage (i n ≫ e.inv), fun n => F.map_injective (by simp [← w n]), fun ε p => (l ε p).mono fun n l => ?_, fun E u k => ?_⟩
    · simpa [c] using σ.isNorm.coneLE_comp l (σ.isNorm.coneLE_of_isIso e.inv)
    obtain ⟨v, k⟩ := d _ (fun n => F.map (u n)) fun n => by simp [← k n]
    exact ⟨F.preimage (e.hom ≫ v), fun n => F.map_injective (by simp [k])⟩
  · obtain ⟨L, i, w, l, d⟩ := h.limit (fun n => F.obj (A n)) (fun n => F.map (f n)) b s fun n => (c ..).1 (u n)
    have e := F.objObjPreimageIso L
    refine ⟨_, fun n => F.preimage (e.hom ≫ i n), fun n => F.map_injective (by simp [w]), fun ε p => (l ε p).mono fun n l => ?_, fun E u k => ?_⟩
    · simpa [c] using σ.isNorm.coneLE_comp (σ.isNorm.coneLE_of_isIso e.hom) l
    obtain ⟨v, k⟩ := d _ (fun n => F.map (u n)) fun n => by simp [← k n]
    exact ⟨F.preimage (v ≫ e.inv), fun n => F.map_injective (by simp [k])⟩

end FormsAsCovers.Shear
