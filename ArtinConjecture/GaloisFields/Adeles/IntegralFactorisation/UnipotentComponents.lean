import ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem am_neg (g : GlobalChoices k) {y : RamanujanSelberg.Ad k} (hy : y ∈ AntiInvariantAdeles g.c) : g.c y = -y := by
  unfold AntiInvariantAdeles at hy
  induction hy using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | neg x _ hx => rw [map_neg, hx]

theorem am_set (g : GlobalChoices k) : (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) = {y | g.c y = -y} := by
  ext y
  exact ⟨fun h => am_neg g h, fun h => AddSubgroup.subset_closure h⟩

theorem am_closed (g : GlobalChoices k) : IsClosed (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) := by
  rw [am_set]
  exact isClosed_eq g.hc.1 continuous_neg

instance am_sc (g : GlobalChoices k) : SigmaCompactSpace (AntiInvariantAdeles g.c) :=
  (am_closed g).isClosedEmbedding_subtypeVal.sigmaCompactSpace

instance sigmaFinite_antiFixedMeasure (g : GlobalChoices k) : SigmaFinite g.μm := by
  have := g.hμm.1
  infer_instance

instance sigmaFinite_adeleMeasure₂ (g : GlobalChoices k) : SigmaFinite g.μ := by
  have := g.hμ.1
  infer_instance

def uM {R : Type} [CommRing R] {N : ℕ} (X : QL.Tri N → R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if i = j then 1 else if h : i < j then X ⟨(i, j), h⟩ else 0

theorem det_unipotentMatrix₂ {R : Type} [CommRing R] {N : ℕ} (X : QL.Tri N → R) : (uM X).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [uM]
  · intro i j hij
    have : ¬ i < j := not_lt.2 (le_of_lt hij)
    have hne : i ≠ j := (ne_of_lt hij).symm
    simp [uM, hne, this]

instance isEmpty_index_zero (N : ℕ) : IsEmpty (QL.OffBlockIndex N 0) :=
  ⟨fun p => p.2.2.2.2 ⟨Nat.zero_le _, by simp [p.1.2.isLt]⟩⟩

def triangleIndexEquiv (N : ℕ) : QL.Tri N ≃ QL.InertMiddleCoordinates N 0 where
  toFun p := ⟨p.1, p.2, Nat.zero_le _, by simp [p.1.2.isLt]⟩
  invFun p := ⟨p.1, p.2.1⟩
  left_inv p := rfl
  right_inv p := rfl

theorem isUnit_unipotentMatrix {R : Type} [CommRing R] {N : ℕ} (X : QL.Tri N → R) : IsUnit (uM X) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_unipotentMatrix₂]; exact isUnit_one

theorem val_unit_unipotentMatrix {N : ℕ} (X : QL.Tri N → RamanujanSelberg.Ad k) : (GlobalChoices.un (uM X)).val = uM X := by
  unfold GlobalChoices.un; rw [dif_pos (isUnit_unipotentMatrix X)]; rfl

theorem map_uM_eq_uM_comp {R S : Type} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) (X : QL.Tri N → R) :
    (uM X).map f = uM (fun p => f (X p)) := by
  ext i j; simp only [uM, Matrix.map_apply, of_apply]; split_ifs <;> simp

theorem act_map (g : GlobalChoices k) {N : ℕ} {S : Type} [CommRing S] (f : RamanujanSelberg.Ad k →+* S) (X : QL.Tri N → RamanujanSelberg.Ad k) :
    (g.act 1 (GlobalChoices.un (uM X))).val.map f = (uM fun p => f (X p))⁻¹ * uM (fun p => f (g.c (X p))) := by
  set U := GlobalChoices.un (uM X)
  have h1 : (g.act 1 U).val = (U⁻¹).val * (g.bar U).val := by
    unfold GlobalChoices.act; simp
  have hb : (g.bar U).val = (uM X).map g.c.toRingHom := by
    unfold GlobalChoices.bar; rw [← val_unit_unipotentMatrix X]; rfl
  have hinv : (uM fun p => f (X p))⁻¹ = (U⁻¹).val.map f := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← map_uM_eq_uM_comp, ← Matrix.map_mul, ← val_unit_unipotentMatrix X]
    simp [U]
  rw [h1, Matrix.map_mul, hb, map_uM_eq_uM_comp, map_uM_eq_uM_comp, hinv]
  rfl

end ArtinGaloisProofs.GlobalIntegralFactorisation
