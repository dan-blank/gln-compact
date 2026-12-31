import ForMathlib.Compatibility02.Lemmas

open MvPolynomial

namespace Derivation

variable {R A B M ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M]

section Graph

variable (T : Type*) [CommRing T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [Module T M]
  [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [IsScalarTower R T M] [IsScalarTower A T M]

def toTrivSqZeroExt (D : Derivation R A M) : A →ₐ[R] TrivSqZeroExt T M where
  toFun a := (algebraMap A T a, D a)
  map_one' := TrivSqZeroExt.ext (map_one _) D.map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext (map_zero _) D.map_zero
  map_add' a b := TrivSqZeroExt.ext (map_add ..) (D.map_add a b)
  map_mul' a b := TrivSqZeroExt.ext (map_mul ..) <| (D.leibniz a b).trans <| by
    rw [← algebraMap_smul T a, ← algebraMap_smul T b, ← op_smul_eq_smul (algebraMap A T b)]
    rfl
  commutes' r :=
    TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply R A T r).symm (D.map_algebraMap r)

@[simp] theorem toTrivSqZeroExt_apply (D : Derivation R A M) (a : A) :
    D.toTrivSqZeroExt T a = .inl (algebraMap A T a) + .inr (D a) :=
  (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm

end Graph

def extendScalars (S : Type*) [CommRing S] [Algebra S A] [Module S M] [IsScalarTower S A M]
    (D : Derivation R A M) (kills : ∀ c : S, D (algebraMap S A c) = 0) : Derivation S A M :=
  { D with map_smul' c a := by simp [Algebra.smul_def, kills] }

@[simp] theorem coe_extendScalars (S : Type*) [CommRing S] [Algebra S A] [Module S M]
    [IsScalarTower S A M] (D : Derivation R A M) (kills : ∀ c : S, D (algebraMap S A c) = 0) :
    ⇑(D.extendScalars S kills) = D := rfl

end Derivation

theorem MvPowerSeries.exists_derivation_coeff_eq (σ : Type*) {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (δ : Derivation R A A) :
    ∃ δ' : Derivation R (MvPowerSeries σ A) (MvPowerSeries σ A),
      ∀ f α, (δ' f).coeff α = δ (f.coeff α) := by
  classical
  let l : MvPowerSeries σ A →ₗ[R] MvPowerSeries σ A := δ.toLinearMap.compLeft _
  have coeff_eq (f α) : (l f).coeff α = δ (f.coeff α) := rfl
  refine ⟨.mk' l fun f g => ?_, coeff_eq⟩
  rw [smul_eq_mul, smul_eq_mul, mul_comm g]
  ext α
  simp [coeff_eq, MvPowerSeries.coeff_mul, Finset.sum_add_distrib, mul_comm (δ _)]
