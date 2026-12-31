module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Defs
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.SameType
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Expansion
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.Orbit

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex AbcNumberFields.Preliminaries₃

variable {g M : ℕ}

def twistTheta (κ : TwistKey g M) (a : Characteristic g M) : BaseRing g :=
  levelRoot M ^ (κ.2.1 a).val • thetaNull M (κ.1 a)

def twistGradient (κ : TwistKey g M) (E : Fin g → Characteristic g M) : BaseRing g :=
  levelRoot M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • gradientForm M (κ.1 ∘ E)

def twistFrame (κ : TwistKey g M) (f : Frame g M) : BaseRing g :=
  levelRoot M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • frameForm M (κ.1 ∘ f)

private theorem levelRoot_pow_val {M : ℕ} (hM : 0 < M) (k : ℕ) :
    levelRoot M ^ (k : ZMod (8 * M ^ 2)).val = levelRoot M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, levelRoot_pow_order hM, one_pow, one_mul]

theorem pullback_twistTheta (hM : 0 < M) (Γ : ThetaSymmetry g M) (a : Characteristic g M) :
    Γ.pullback (twistTheta Γ.typeKey a) = thetaNull M a := by
  rw [twistTheta, ThetaSymmetry.typeKey, levelRoot_pow_val hM, map_smul, ← Γ.thetaNull_eq a]

theorem pullback_twistGradient (hM : 0 < M) (Γ : ThetaSymmetry g M) (E : Fin g → Characteristic g M) :
    Γ.pullback (twistGradient Γ.typeKey E) = gradientForm M E := by
  have hk : ((Γ.gradientExponent : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.gradientExponent + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.pullback (levelRoot M ^ ((Γ.gradientExponent : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • gradientForm M (Γ.perm ∘ E)) = _
  rw [hk, levelRoot_pow_val hM, map_smul, ← Γ.gradientForm_eq E]

theorem pullback_twistFrame (hM : 0 < M) (Γ : ThetaSymmetry g M) (f : Frame g M) :
    Γ.pullback (twistFrame Γ.typeKey f) = frameForm M f := by
  have key : frameForm M f = levelRoot M ^ (Γ.volumeExponent + ∑ s, Γ.exponent (f s)) •
      Γ.pullback (frameForm M (Γ.perm ∘ f)) := by
    have hθ : (fun s => thetaNull M (f s)) =
        fun s => levelRoot M ^ Γ.exponent (f s) • Γ.pullback (thetaNull M (Γ.perm (f s))) :=
      funext fun s => Γ.thetaNull_eq (f s)
    rw [frameForm, hθ, modularJacobian_smul_rows, Γ.modularJacobian_pullback, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.volumeExponent : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.volumeExponent + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.pullback (levelRoot M ^ ((Γ.volumeExponent : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • frameForm M (Γ.perm ∘ f)) = _
  rw [hk, levelRoot_pow_val hM, map_smul, ← key]

end AbcNumberFields.ThetaHeights.Relations
