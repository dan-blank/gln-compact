import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueRational
import AnabelianGeometry.Foundations.Valuations.GaussRing.OfSpecialisationDatum
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace GaloisReductionSurjection

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData GaussResidueInRatFunc Polynomial

theorem isGalois_ratFunc_ma {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'} : IsGalois (RatFunc k') (MarkedLineTower l a) :=
  twT_isGalois k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)

attribute [local instance] isGalois_ratFunc_ma

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def restrictToValuationRing (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) : P.w ≃+* P.w where
  toFun x := ⟨σ (x : MarkedLineTower l a), (hk σ x).2 x.2⟩
  invFun x := ⟨σ.symm (x : MarkedLineTower l a), (hk σ (σ.symm x)).1 (by simp)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

def sb (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) :
    IsLocalRing.ResidueField P.w ≃+* IsLocalRing.ResidueField P.w :=
  IsLocalRing.ResidueField.mapEquiv (restrictToValuationRing P hk σ)

theorem sb_apply_residue (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) (x : P.w) :
    sb P hk σ (IsLocalRing.residue P.w x) = IsLocalRing.residue P.w (restrictToValuationRing P hk σ x) := by
  rw [sb, IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]; rfl

theorem residueAction_one (P : Pre l a u) (hk : Keep l P) (m : IsLocalRing.ResidueField P.w) : sb P hk 1 m = m := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective m
  rw [sb_apply_residue]; congr 1

theorem residueAction_mul (P : Pre l a u) (hk : Keep l P) (σ τ : MarkedLineGaloisGroup l a) (m : IsLocalRing.ResidueField P.w) :
    sb P hk (σ * τ) m = sb P hk σ (sb P hk τ m) := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective m
  rw [sb_apply_residue, sb_apply_residue, sb_apply_residue]; congr 1

def residueEmbeddingPreimage (P : Pre l a u) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (y : MarkedLineTower l (abar u a)) :
    IsLocalRing.ResidueField P.w := (ho y).choose

theorem j_apply_jinv (P : Pre l a u) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (y : MarkedLineTower l (abar u a)) :
    P.j (residueEmbeddingPreimage P ho y) = y := (ho y).choose_spec

theorem jinv_eq_of_j_eq (P : Pre l a u) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) {y : MarkedLineTower l (abar u a)}
    {m : IsLocalRing.ResidueField P.w} (h : P.j m = y) : residueEmbeddingPreimage P ho y = m :=
  P.j.injective ((j_apply_jinv P ho y).trans h.symm)

def g (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    (y : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u)) := P.j (sb P hk σ (residueEmbeddingPreimage P ho y))

theorem g_eq (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    {y : MarkedLineTower l (abar u a)} {m : IsLocalRing.ResidueField P.w} (h : P.j m = y) :
    g P hk ho σ y = P.j (sb P hk σ m) := by
  rw [g, jinv_eq_of_j_eq P ho h]

theorem residue_action_fixes_ratFunc_preimage (P : Pre l a u) (hk : Keep l P) (σ : MarkedLineGaloisGroup l a) (c : RatFunc (ClosureResidueField u))
    (m : IsLocalRing.ResidueField P.w)
    (h : P.j m = algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) c) : sb P hk σ m = m := by
  have hq : ∀ q : u[X], sb P hk σ (IsLocalRing.residue P.w (phi P q)) = IsLocalRing.residue P.w (phi P q) := by
    intro q
    rw [sb_apply_residue]; congr 1
    apply Subtype.ext
    show σ ((phi P q : P.w) : MarkedLineTower l a) = _
    rw [phi_coe]; exact σ.commutes _
  have hp : ∀ p : (ClosureResidueField u)[X], ∃ q : u[X], P.j (IsLocalRing.residue P.w (phi P q)) =
      algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) (algebraMap _ (RatFunc (ClosureResidueField u)) p) := by
    intro p
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    exact ⟨q, j_phi P q⟩
  obtain ⟨q1, h1⟩ := hp c.num
  obtain ⟨q2, h2⟩ := hp c.denom
  have hm : m = IsLocalRing.residue P.w (phi P q1) / IsLocalRing.residue P.w (phi P q2) := by
    apply P.j.injective
    rw [map_div₀, h1, h2, ← map_div₀, RatFunc.num_div_denom, h]
  rw [hm, map_div₀, hq, hq]

def gA (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a) :
    MarkedLineTower l (abar u a) →ₐ[RatFunc (ClosureResidueField u)] AlgebraicClosure (RatFunc (ClosureResidueField u)) where
  toFun := g P hk ho σ
  map_one' := by
    rw [g_eq P hk ho σ (m := 1) (by rw [map_one]; rfl), map_one, map_one]
  map_mul' y z := by
    rw [g_eq P hk ho σ (m := residueEmbeddingPreimage P ho y * residueEmbeddingPreimage P ho z)
      (by rw [map_mul, j_apply_jinv, j_apply_jinv]; rfl), map_mul, map_mul]; rfl
  map_zero' := by
    rw [g_eq P hk ho σ (m := 0) (by rw [map_zero]; rfl), map_zero, map_zero]
  map_add' y z := by
    rw [g_eq P hk ho σ (m := residueEmbeddingPreimage P ho y + residueEmbeddingPreimage P ho z)
      (by rw [map_add, j_apply_jinv, j_apply_jinv]; rfl), map_add, map_add]; rfl
  commutes' c := by
    have h : P.j (residueEmbeddingPreimage P ho (algebraMap (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a)) c)) =
        algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) c := j_apply_jinv P ho _
    show P.j (sb P hk σ _) = _
    rw [residue_action_fixes_ratFunc_preimage P hk σ c _ h, h]

theorem gA_mem_ma_abar (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    (y : MarkedLineTower l (abar u a)) : gA P hk ho σ y ∈ MarkedLineTower l (abar u a) := by
  exact (AlgHom.fieldRange_of_normal (gA P hk ho σ)).le (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)

def eA (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a) :
    MarkedLineTower l (abar u a) →ₐ[RatFunc (ClosureResidueField u)] MarkedLineTower l (abar u a) where
  toFun y := ⟨gA P hk ho σ y, gA_mem_ma_abar P hk ho σ y⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' y z := Subtype.ext (map_mul _ y z)
  map_zero' := Subtype.ext (map_zero _)
  map_add' y z := Subtype.ext (map_add _ y z)
  commutes' c := Subtype.ext ((gA P hk ho σ).commutes c)

def rA (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a) :
    MarkedLineGaloisGroup l (abar u a) :=
  AlgEquiv.ofBijective (eA P hk ho σ)
    (haveI : Module.IsTorsionFree (RatFunc (ClosureResidueField u)) (MarkedLineTower l (abar u a)) :=
      DivisionSemiring.to_moduleIsTorsionFree
    Algebra.IsAlgebraic.algHom_bijective _)

theorem coe_rA_apply (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) (σ : MarkedLineGaloisGroup l a)
    (y : MarkedLineTower l (abar u a)) : ((rA P hk ho σ y : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) =
      g P hk ho σ y := rfl

def r (P : Pre l a u) (hk : Keep l P) (ho : ∀ y : MarkedLineTower l (abar u a), ∃ m, P.j m = y) :
    MarkedLineGaloisGroup l a →* MarkedLineGaloisGroup l (abar u a) where
  toFun := rA P hk ho
  map_one' := by
    ext y
    rw [coe_rA_apply, g_eq P hk ho 1 (j_apply_jinv P ho y), residueAction_one, j_apply_jinv]; rfl
  map_mul' σ τ := by
    ext y
    rw [AlgEquiv.mul_apply, coe_rA_apply, coe_rA_apply, g_eq P hk ho _ (j_apply_jinv P ho y), residueAction_mul,
      g_eq P hk ho σ (m := sb P hk τ (residueEmbeddingPreimage P ho y)) (by rw [coe_rA_apply, g])]

end GaloisReductionSurjection

open GaloisReductionSurjection

end G
end PadicSections
