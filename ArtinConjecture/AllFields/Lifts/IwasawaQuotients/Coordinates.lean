import ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.ChangeOfCoefficients
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.GaloisLifts.Cut
open ArtinSoluble Iwasawa IsLocalRing Module Function Ideal
variable {p : ℕ} [Fact p.Prime] {σ W W' B Γ H Δ : Type} [CommRing W] [CommRing W'] [CommRing B] [CommGroup Γ] [TopologicalSpace Γ]
  [CommGroup H] [TopologicalSpace H] [CommGroup Δ] [TopologicalSpace Δ] {I J : Ideal (Iwasawa W Γ)} {X Y : Set Γ} {t : Γ}

def ones (J : Ideal (Iwasawa W Γ)) : Subgroup Γ := ((Ideal.Quotient.mk J).toMonoidHom.comp (of W)).ker

theorem mem_ones : t ∈ ones J ↔ of W t - 1 ∈ J := Ideal.Quotient.eq
theorem aug_le : augIdeal W X ≤ J ↔ ∀ t ∈ X, t ∈ ones J := by simp only [augIdeal_le, mem_ones]
variable (p) in
def Gen (I : Ideal (Iwasawa W Γ)) (X : Set Γ) : Prop := ∀ J, I ≤ J → ↑p ∈ J → (∀ t ∈ X, t ∈ ones J) → ∀ t, t ∈ ones J

theorem Gen.map (h : Gen p I X) (ι : W →+* W') : Gen p (I.map (mapCoeff Γ ι)) X := fun J => by
  simpa [mem_ones, map_le_iff_le_comap] using h (J.comap (mapCoeff Γ ι))

variable [IsCoef p W] [IsCoef p W'] [IsFiniteZpModule p Γ] [IsFiniteZpModule p H] [IsFiniteZpModule p Δ]

theorem isClosed_ones (J : Ideal (Iwasawa W Γ)) (p) [IsCoef p W] [IsFiniteZpModule p Γ] : IsClosed (ones J : Set Γ) := by
  have := aug_le.1 ((augIdeal_topologicalClosure (A := W) (ones J : Set Γ)).trans_le (aug_le.2 fun _ => id))
  rw [Subgroup.closure_eq] at this
  exact isClosed_of_closure_subset this

theorem max_le (hp : ↑p ∈ J) (h : ∀ t, t ∈ ones J) : maximalIdeal _ ≤ J := by
  rw [Iwasawa.maximalIdeal_eq, IsCoef.maximalIdeal_eq]
  exact sup_le (by simpa [map_span] using hp) (aug_le.2 fun t _ => h t)

theorem Gen.surj [Algebra W B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] (h : Gen p I X) (f : B →ₐ[W] Iwasawa W Γ)
    (loc : (maximalIdeal B).map f ≤ maximalIdeal _) (e : ∀ t ∈ X, of W t ∈ f.range) : Surjective ((Quotient.mkₐ W I).comp f) := by
  have k (x) (r : x ∈ f.range) (m : x ∈ maximalIdeal _) : x ∈ (maximalIdeal B).map f ⊔ I := by
    obtain ⟨x, rfl⟩ := r
    exact mem_sup_left (mem_map_of_mem f fun u => m (u.map f))
  have hp := k p (natCast_mem _ _) (PComplete.mem_maximalIdeal p _)
  have le := max_le hp (h _ le_sup_right hp fun t m => mem_ones.2 (k _ (sub_mem (e t m) (one_mem _)) (Tr.IwasawaLayers.of_mem_max t)))
  have : IsHausdorff ((maximalIdeal B).map ((Ideal.Quotient.mk I).comp f.toRingHom)) (_ ⧸ I) := by
    rw [← map_map]
    exact IsHausdorff.map_algebraMap_iff.2 (.of_isLocalRing ((maximalIdeal B).map f) _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top loc))
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal B) ((Ideal.Quotient.mk I).comp f.toRingHom) <|
    Ideal.Quotient.mk_surjective.forall.2 <| Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨algebraMap W _ (aug W Γ x), Ideal.Quotient.eq.2 ?_⟩
  rw [← map_map, RingHom.comp_apply, ← map_sub, mem_quotient_iff_mem_sup]
  exact le (by simp [Iwasawa.isUnit_iff])

theorem Gen.surj_push {e : H →ₜ* Γ} (h : Gen p I (.range e)) : Surjective ((Quotient.mkₐ W I).comp (push W e)) :=
  h.surj _ (map_le_iff_le_comap.2 fun x m u => m (isUnit_of_map_unit (push W e) x u)) (Set.forall_mem_range.2 fun x => ⟨_, push_of e x⟩)

variable (p) in
structure Pres (I : Ideal (Iwasawa W Γ)) (e : H →ₜ* Γ) (c : H →ₜ* Δ) : Prop where
  gen : Gen p I (.range e)
  mem : ∀ x, push W e x ∈ I ↔ push W c x = 0

variable {e : H →ₜ* Γ} {c : H →ₜ* Δ}

theorem Pres.lift [Algebra W B] (h : Pres p I e c) (F : Iwasawa W H →ₐ[W] B) (k : ∀ x, c x = 1 → F (of W x) = 1) :
    ∃ π : Iwasawa W Γ →ₐ[W] B, (∀ x, π (push W e x) = F x) ∧ RingHom.ker π = I ⊔ (RingHom.ker F).map (push W e) := by
  have le : RingHom.ker (push W c) ≤ RingHom.ker F := by rw [ker_push, augIdeal_le]; intro x m; simp [k x m]
  obtain ⟨π, hπ⟩ : ∃ π : (_ ⧸ I) →ₐ[W] B, ∀ x, π (Ideal.Quotient.mk I (push W e x)) = F x :=
    ⟨_, AlgHom.liftOfSurjective_apply _ h.gen.surj_push F fun x m => le ((h.mem x).1 (Quotient.eq_zero_iff_mem.1 m))⟩
  refine ⟨π.comp (Quotient.mkₐ W I), hπ, le_antisymm (fun x m => ?_) (sup_le (fun x m => by simp [Quotient.eq_zero_iff_mem.2 m])
    (map_le_iff_le_comap.2 fun x m => (hπ x).trans m))⟩
  obtain ⟨y, hy⟩ := h.gen.surj_push (Ideal.Quotient.mk I x)
  rw [← sub_add_cancel x (push W e y)]
  exact Submodule.add_mem_sup (Ideal.Quotient.eq.1 hy.symm) (mem_map_of_mem _ ((hπ y).symm.trans ((congrArg π hy).trans m)))

theorem Pres.exists_hom (h : Pres p I e c) : ∃ π : Iwasawa W Γ →ₐ[W] Iwasawa W Δ, (∀ x, π (push W e x) = push W c x) ∧ RingHom.ker π = I :=
  (h.lift (push W c) (by simp +contextual)).imp fun _ k => ⟨k.1, k.2.trans (sup_eq_left.2 (map_le_iff_le_comap.2 fun x => (h.mem x).2))⟩

theorem Pres.map (h : Pres p I e c) (ι : W →+* W') : Pres p (I.map (mapCoeff Γ ι)) e c := by
  refine ⟨h.gen.map ι, fun x => ⟨fun m => ?_, fun m => ?_⟩⟩
  · obtain ⟨π, hπ, k⟩ := h.exists_hom
    let G := (mapCoeff Δ ι).comp π.toRingHom
    have hp := PComplete.mem_maximalIdeal p (Iwasawa W' Δ)
    have z (x) (m : x ∈ I) : G x = 0 := by simp [G, show π x = 0 from k.ge m]
    have v (x) : G (of W (e x)) = of W' (c x) := by simpa [G] using congrArg (mapCoeff Δ ι) (hπ (of W x))
    have loc (t) : G (of W t) - 1 ∈ maximalIdeal _ := by
      simpa [mem_ones] using h.gen ((maximalIdeal _).comap G) (fun x m => by simp [z x m]) (by simpa using hp)
        (Set.forall_mem_range.2 fun x => by simpa [mem_ones, v] using Tr.IwasawaLayers.of_mem_max (W := W') (c x)) t
    obtain ⟨F, Fa, Fo⟩ := exists_ringHom (algebraMap W' _) _ hp (G.toMonoidHom.comp (of W)) loc
    have a : G = F.comp (mapCoeff Γ ι) := ringHom_ext' _ hp loc (by simp [G, Fa]) (by simp [Fo])
    have b : F.comp (push W' e).toRingHom = (push W' c).toRingHom :=
      ringHom_ext' _ hp (fun x => by simpa [Fo] using loc (e x)) (by simp [Fa]) (by simp [Fo, v])
    exact (RingHom.congr_fun b x).symm.trans ((map_le_iff_le_comap (K := RingHom.ker F)).2 (fun y m => (RingHom.congr_fun a y).symm.trans (z y m)) m)
  · refine (ker_push c).trans_le (c := (I.map (mapCoeff Γ ι)).comap (push W' e)) (augIdeal_le.2 fun y (k : c y = 1) => ?_) m
    simpa using mem_map_of_mem (mapCoeff Γ ι) ((h.mem (of W y - 1)).2 (by simp [k]))

variable [Fintype σ] [DecidableEq σ] {z : σ → Γ} {Z : Subgroup (CommGroup.torsion Γ)}

variable (p) in
abbrev bas (i : σ) : Multiplicative (σ → ℤ_[p]) := .ofAdd (Pi.single i 1)

variable (p) in
def emb (z : σ → Γ) : CommGroup.torsion Γ × Multiplicative (σ → ℤ_[p]) →ₜ* Γ :=
  ⟨(Subgroup.subtype _).coprod (IsFiniteZpModule.exists_lift (p := p) z).choose.toMonoidHom, IsFiniteZpModule.continuous _⟩

@[simp] theorem emb_inl (t) : emb p z (t, 1) = t := (congrArg (t.1 * ·) (map_one (IsFiniteZpModule.exists_lift (p := p) z).choose)).trans (mul_one _)
@[simp] theorem emb_inr (i) : emb p z (1, bas p i) = z i := (one_mul _).trans ((IsFiniteZpModule.exists_lift z).choose_spec i)

scoped instance instIsFiniteZpModuleQuotientSubtypeMemSubgroupTorsion_oRD : IsFiniteZpModule p (CommGroup.torsion Γ ⧸ Z) := have := (Set.toFinite (Z : Set (CommGroup.torsion Γ))).isClosed; inferInstance

variable (p σ Z) in
def quo : CommGroup.torsion Γ × Multiplicative (σ → ℤ_[p]) →ₜ* (_ ⧸ Z) × Multiplicative (σ → ℤ_[p]) :=
  ⟨(QuotientGroup.mk' Z).prodMap (.id _), IsFiniteZpModule.continuous _⟩

@[simp] theorem quo_apply (x) : quo p σ Z x = (↑x.1, x.2) := rfl
variable (h : Pres p I (emb p z) (quo p σ Z))
include h

end ArtinAllFields.GaloisLifts.Cut
