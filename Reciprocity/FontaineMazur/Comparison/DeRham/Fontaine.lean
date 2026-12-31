import Reciprocity.FontaineMazur.DeRham.Statement
import Reciprocity.FontaineMazur.Comparison.DeRham.Invariants
import PadicHodgeTheory.PeriodRings.TateCyclotomicCharacter

open TensorProduct Module Matrix

noncomputable section

namespace FontaineMazurTheory.Checks.DeRhamExamples

variable {ℓ : ℕ} [Fact ℓ.Prime]

scoped instance instFiniteResidueFieldPadicInt : Finite (IsLocalRing.ResidueField ℤ_[ℓ]) :=
  Finite.of_equiv _ PadicInt.residueField.symm.toEquiv

def action (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : DeRhamPeriods ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ where
  toRingHom := PeriodRingTheory.act ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) g
  commutes' x := (PeriodRingTheory.act_toB g _).trans (congrArg _ (PeriodRingTheory.deRhamPlusAction_padic g x))

theorem action_apply (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (b : DeRhamPeriods ℓ) :
    action g b = PeriodRingTheory.act ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) g b := rfl

theorem action_mul (g h : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (b : DeRhamPeriods ℓ) :
    action (g * h) b = action g (action h b) := by
  simp only [action_apply, map_mul, RingAut.mul_apply]

theorem isLift_iff (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (φ : DeRhamPeriods ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ) :
    PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ.toRingHom ↔
      φ = action g := by
  rw [PeriodRingTheory.isLift_iff (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])]
  exact ⟨fun h => AlgHom.coe_ringHom_injective h, fun h => h ▸ rfl⟩

def embedding : PadicAlgCl ℓ →+* DeRhamPeriods ℓ := (PeriodRingTheory.toB ℓ _).comp (PeriodRingTheory.emb ℓ ℤ_[ℓ] ℚ_[ℓ])

theorem action_embedding (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (x : PadicAlgCl ℓ) :
    action g (embedding x) = embedding (g x) :=
  (PeriodRingTheory.act_toB g _).trans (congrArg _ (PeriodRingTheory.deRhamPlusAction_embedding g x))

section Local

variable (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]

scoped instance (priority := high) : Algebra L (DeRhamPeriods ℓ) :=
  (embedding.comp L.val.toRingHom).toAlgebra

theorem action_algebraMap (g : L.fixingSubgroup) (k : L) :
    action g.1 (algebraMap L (DeRhamPeriods ℓ) k) = algebraMap L (DeRhamPeriods ℓ) k :=
  (action_embedding g.1 k.1).trans (congrArg _ (g.2 k))

def Fontaine (τ : L.fixingSubgroup → V →ₗ[ℚ_[ℓ]] V) : Prop :=
  finrank L (invariantSpace L (fun g : L.fixingSubgroup => action g.1) τ (action_algebraMap L)) =
    finrank ℚ_[ℓ] V

theorem spanned_iff_fontaine [FiniteDimensional ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] V]
    (τ : L.fixingSubgroup → V →ₗ[ℚ_[ℓ]] V) :
    Spanned (fun g : L.fixingSubgroup => action g.1) τ ↔ Fontaine L τ := by
  refine spanned_iff_finrank (B := DeRhamPeriods ℓ) L (action_algebraMap L) fun b hb => ?_
  obtain ⟨y, rfl⟩ := PeriodRingTheory.fixed_BdR (p := ℓ) (O := ℤ_[ℓ]) L.fixingSubgroup L.fixingSubgroup_isOpen
    (x := b) fun g hg => hb ⟨g, hg⟩
  refine ⟨⟨y, ?_⟩, rfl⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact fun g => embedding.injective ((action_embedding g.1 y).symm.trans (hb g))

end Local

variable {F : Type} [Field F] {r : ℕ} (e : AlgebraicClosure F →+* PadicAlgCl ℓ)

def localField : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
  IntermediateField.adjoin ℚ_[ℓ] (Set.range (e.comp (algebraMap F _)))

instance [NumberField F] : FiniteDimensional ℚ_[ℓ] (localField e) := by
  let b := Module.finBasis ℚ F
  let L := IntermediateField.adjoin ℚ_[ℓ] (Set.range fun i => e.comp (algebraMap F _) (b i))
  have : FiniteDimensional ℚ_[ℓ] L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h : localField e ≤ L := IntermediateField.adjoin_le_iff.2 <| Set.range_subset_iff.2 fun x => by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem L _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  exact .of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h)

theorem exists_restriction {K L : Type} [Field K] [Field L] [Algebra F K] [Normal F K] (e : K →+* L)
    (g : L ≃+* L) (hg : ∀ x : F, g (e (algebraMap F K x)) = e (algebraMap F K x)) :
    ∃ σ : Gal(K/F), ∀ x, e (σ x) = g (e x) := by
  algebraize [e, e.comp (algebraMap F K)]
  exact ⟨_, (AlgEquiv.ofRingEquiv (R := F) (f := g) hg).restrictNormal_commutes K⟩

theorem exists_restriction_iff (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) :
    (∃ σ : Gal(AlgebraicClosure F/F), ∀ x, e (σ x) = g (e x)) ↔ g ∈ (localField e).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨σ, hσ⟩ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨x, rfl⟩ := hx; simp [← hσ]
    | algebraMap x => exact g.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  · exact fun h => exists_restriction e g.toRingEquiv fun x =>
      h _ (IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩)

def restrict (g : (localField e).fixingSubgroup) : Gal(AlgebraicClosure F/F) :=
  ((exists_restriction_iff e g.1).2 g.2).choose

theorem restrict_spec (g : (localField e).fixingSubgroup) (x) : e (restrict e g x) = g.1 (e x) :=
  ((exists_restriction_iff e g.1).2 g.2).choose_spec x

theorem exists_eq_restrict {g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])} {σ : Gal(AlgebraicClosure F/F)}
    (h : ∀ x, e (σ x) = g (e x)) : ∃ hg, restrict e ⟨g, hg⟩ = σ :=
  ⟨(exists_restriction_iff e g).1 ⟨σ, h⟩,
    AlgEquiv.ext fun x => e.injective ((restrict_spec e _ x).trans (h x).symm)⟩

def localRep {E : Type} [Field E] [Algebra ℚ_[ℓ] E] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) E)
    (g : (localField e).fixingSubgroup) : (Fin r → E) →ₗ[ℚ_[ℓ]] Fin r → E :=
  (ρ (restrict e g)).val.mulVecLin.restrictScalars ℚ_[ℓ]

def DeRhamAt (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  Spanned (fun g : (localField e).fixingSubgroup => action g.1) (localRep e ρ)

theorem isDeRham_iff (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) :
    IsDeRham ρ ↔ ∀ e, DeRhamAt e ρ := by
  refine forall_congr' fun e => Eq.congr_left (congrArg _ (Set.ext fun d => ⟨fun h g => ?_, ?_⟩))
  · exact h g.1 _ _ (restrict_spec e g) ((isLift_iff _ _).2 rfl)
  · intro h g σ φ hσ hφ
    obtain ⟨hg, rfl⟩ := exists_eq_restrict e hσ
    rw [(isLift_iff _ _).1 hφ]
    exact h ⟨g, hg⟩

theorem deRhamAt_iff_fontaine [NumberField F] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] (j : E →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) E) :
    DeRhamAt e ((GeneralLinearGroup.map j.toRingHom).comp ρ) ↔ Fontaine (localField e) (localRep e ρ) :=
  (spanned_map_iff j fun g => (ρ (restrict e g)).val).trans (spanned_iff_fontaine _ _)

theorem isDeRham_iff_fontaine [NumberField F] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] (j : E →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) E) :
    IsDeRham ((GeneralLinearGroup.map j.toRingHom).comp ρ) ↔
      ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ, Fontaine (localField e) (localRep e ρ) :=
  (isDeRham_iff _).trans (forall_congr' fun e => deRhamAt_iff_fontaine e j ρ)

theorem nonempty_embedding (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L] [IsAlgClosed L]
    [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K] : Nonempty (K →+* L) :=
  have : Algebra.IsAlgebraic ℚ K := .trans ℚ F K
  ⟨(IsAlgClosed.lift : K →ₐ[ℚ] L).toRingHom⟩

end FontaineMazurTheory.Checks.DeRhamExamples
