import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.IteratedProduct

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
  {N : Type*} [Category N] [Preadditive N] [HasZeroObject N] [HasShift N ℤ] [∀ n : ℤ, (shiftFunctor N n).Additive] [Pretriangulated N]
  (F : D ⥤ V) [F.CommShift ℤ] [F.IsTriangulated] (G : M ⥤ N) [G.CommShift ℤ] [G.IsTriangulated] {k : Constants} {C : ℝ}

theorem exists_comap [F.IsEquivalence] (σ : Stability D) : ∃ τ : Stability V, τ.comap F = σ := by
  have j : F ⊣ F.inv := F.asEquivalence.toAdjunction
  let := j.rightAdjointCommShift ℤ
  have := j.commShift_of_leftAdjoint ℤ
  have := j.isTriangulated_rightAdjoint
  have e X : F.inv.obj (F.obj X) ≅ X := (F.asEquivalence.unitIso.app X).symm
  exact ⟨σ.comap F.inv, Stability.eq_of_eq (ext_below fun _ X => below_congr (σ := σ) (e X)) (funext fun X => σ.additive.iso (e X))⟩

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

theorem IsIterated.comap [F.IsEquivalence] [G.IsEquivalence] {row : ℤ → N → V} {σ τ} (h : IsIterated k C row σ τ) {row' : ℤ → M → D}
    (e : ∀ n E, row n (G.obj E) ≅ F.obj (row' n E)) : IsIterated k C row' (σ.comap F) (τ.comap G) := by
  obtain ⟨rel, i, h⟩ := h
  refine ⟨Relation.Map rel (·.comap F) (·.comap G), ⟨i.le, fun n _ _ _ t => (isExt_map_iff F).1 ((i.exact n (t.map G)).of_iso (e ..) (e ..) (e ..)),
    ?_, ?_, ?_, ?_⟩, _, _, h, rfl, rfl⟩
  · rintro _ _ ⟨σ, τ, h, rfl, rfl⟩; exact isComplete_comap F (i.complete h)
  · rintro _ _ ⟨σ, τ, h, rfl, rfl⟩ E; exact (i.Z h _).trans (Finset.sum_congr rfl fun n _ => congrArg _ (σ.additive.iso (e n E)))
  · rintro _ _ ⟨σ, τ, h, rfl, rfl⟩ n E; simpa [σ.mass_iso (e n E)] using i.le_mass h n (G.obj E)
  rintro _ _ ρ d ⟨σ, τ, h, rfl, rfl⟩ p l t c z
  obtain ⟨ρ, rfl⟩ := exists_comap F ρ
  have e := F.objObjPreimageIso
  obtain ⟨τ', h, u⟩ := i.lift (σ' := ρ) h p l
    ⟨fun _ X b => below.of_iso (σ := ρ) (t.below (b.of_iso (e X).symm)) (e X), fun _ X b => above.of_iso (σ := ρ) (t.above (b.of_iso (e X).symm)) (e X)⟩
    ⟨fun X => by simpa [Stability.mass_iso _ (e X)] using c.le (F.objPreimage X), fun X => by simpa [Stability.mass_iso _ (e X)] using c.ge (F.objPreimage X)⟩
    fun X => by rw [← σ.mass_iso (e X), ← σ.additive.iso (e X), ← ρ.additive.iso (e X), ← σ.mass_comap]; exact z _
  exact ⟨_, ⟨_, _, h, rfl, rfl⟩, fun _ _ b => u.1 b, fun _ _ b => u.2 b⟩

end FormsAsCovers.Shear
