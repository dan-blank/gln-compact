import ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineInclusion
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

noncomputable section
namespace ArtinSoluble.P.Cris
open PadicHodge TensorProduct
variable {p : ℕ} [Fact p.Prime] {m n : Type} [Fintype m] [Fintype n] {H H' : Subgroup (Γ p)}

theorem regular (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : PeriodModulesAndTowers.Regular σB K.fixingSubgroup (Module.finrank ℚ_[p] (PeriodModulesAndTowers.MaximalUnramifiedSubfield K)) :=
  PeriodModulesAndTowers.regCris (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K inferInstance

section
variable {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']

@[simp] theorem tensorMap_tmul (f : B →ₐ[ℤ_[p]] B) (a : Qp p) (b : B) : algClosureTensorMap f (a ⊗ₜ b) = a ⊗ₜ f b := rfl

theorem cmap_tmap_comm {f : B →ₐ[ℤ_[p]] B} {f' : B' →ₐ[ℤ_[p]] B'} {j : B →ₐ[ℤ_[p]] B'} (h : ∀ x, j (f x) = f' (j x)) (x) :
    coeffTensorMap (Qp p) j (algClosureTensorMap f x) = algClosureTensorMap f' (coeffTensorMap (Qp p) j x) := by
  induction x with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | tmul a b => exact congrArg (a ⊗ₜ ·) (h b)

theorem fixed_induction [IsDomain B] (hp : (p : B) ≠ 0) (x : Qp p ⊗[ℤ_[p]] B) (S : Submodule (Qp p) (Qp p ⊗[ℤ_[p]] B))
    (h : ∀ b, (∀ f : B →ₐ[ℤ_[p]] B, algClosureTensorMap f x = x → f b = b) → 1 ⊗ₜ b ∈ S) : x ∈ S := by
  classical
  have : FaithfulSMul ℤ_[p] B := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun a e => by
    by_contra n
    rw [PadicInt.unitCoeff_spec n, map_mul, map_pow, map_natCast] at e
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ hp) e)
  have : FaithfulSMul ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
  obtain ⟨N, _, e⟩ := exists_finite_submodule_left_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨y, hy⟩ := e rfl
  let b := Module.Free.chooseBasis ℤ_[p] N
  obtain ⟨c, rfl⟩ := eq_repr_basis_left b y
  rw [Finsupp.sum_fintype _ _ (by simp)] at hy
  rw [← hy, map_sum]
  refine sum_mem fun i _ => ?_
  have := S.smul_mem (b i) (h (c i) fun f e => by
    have : ∑ i, b i ⊗ₜ[ℤ_[p]] f (c i) = ∑ i, b i ⊗ₜ c i :=
      Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype (by simpa [← hy] using e)
    simpa [Finsupp.single_apply] using congrArg (equivFinsuppOfBasisLeft b · i) this)
  simpa [smul_tmul'] using this

end

variable (p) in
abbrev BcrisScalarExtension : Type := Qp p ⊗[ℤ_[p]] Bcris p

def Per (H : Subgroup (Γ p)) (r : Γ p → Matrix n n (Qp p)) : Prop :=
  ∃ x : n → BcrisScalarExtension p, x ≠ 0 ∧ algClosureTensorMap φB ∘ x = x ∧ ∀ g ∈ H, mvec (r g) (algClosureTensorMap (σB g) ∘ x) = x

variable [DecidableEq n] {r : Γ p → Matrix n n (Qp p)}

theorem σ_φ (g : Γ p) (x : BcrisScalarExtension p) : algClosureTensorMap (σB g) (algClosureTensorMap φB x) = algClosureTensorMap φB (algClosureTensorMap (σB g) x) := cmap_tmap_comm (W.galois_frobenius_comm_bcris g) x

theorem σ_mul (g h : Γ p) (x : BcrisScalarExtension p) : algClosureTensorMap (σB g) (algClosureTensorMap (σB h) x) = algClosureTensorMap (σB (g * h)) x := by
  induction x using TensorProduct.induction_on <;> simp_all [(regular (⊥ : PadicCoeffField p)).mul]

end ArtinSoluble.P.Cris
