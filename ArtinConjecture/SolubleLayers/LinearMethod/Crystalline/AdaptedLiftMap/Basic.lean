import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk Matrix
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {Γ C R S n m : Type} [Group Γ] [TopologicalSpace Γ]
  [NormedCommRing C] [NormedCommRing R] [NormedCommRing S] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def tws [Algebra C R] [ContinuousSMul C R] (χ : Γ →ₜ* Cˣ) (r : Γ →ₜ* Matrix n n R) : Γ →ₜ* Matrix n n R where
  toFun g := (χ g : C) • r g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]
  continuous_toFun := (Units.continuous_val.comp χ.continuous).smul r.continuous

@[simp] theorem twistedMatRep_apply [Algebra C R] [ContinuousSMul C R] (χ : Γ →ₜ* Cˣ) (r : Γ →ₜ* Matrix n n R) (g) : tws χ r g = (χ g : C) • r g := rfl

def matrixRepBaseChange (f : R →+* S) (hf : Continuous f) (r : Γ →ₜ* Matrix n n R) : Γ →ₜ* Matrix n n S :=
  ⟨f.mapMatrix.toMonoidHom.comp r.toMonoidHom, r.continuous.matrix_map hf⟩

@[simp] theorem matrixRepBaseChange_apply (f : R →+* S) (hf) (r : Γ →ₜ* Matrix n n R) (g i j) : matrixRepBaseChange f hf r g i j = f (r g i j) := rfl

def bd (r : Γ →ₜ* Matrix n n R) : (n → R) →ₗ[R] Γ → n → R := .pi fun g => (r g - 1).mulVecLin

theorem bd_apply (r : Γ →ₜ* Matrix n n R) (v g) : bd r v g = (r g - 1) *ᵥ v := rfl

theorem bd_mem (r : Γ →ₜ* Matrix n n R) (v) : bd r v ∈ cocycles r :=
  ⟨((map_continuous r).sub continuous_const).matrix_mulVec continuous_const, fun g h => by simp [bd_apply, sub_mulVec, mulVec_sub]⟩

variable [Algebra (Unr p) R] [Coef p R] {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : ContinuousWeilRep K R n} (h : ∀ w, r (weilToGalois w) = ρ w)
  {z z' : K.fixingSubgroup → n → R} {b : K.fixingSubgroup}

def ofGalL : cocycles r →ₗ[R] Coh ρ := ⟨⟨fun z => ofGal ρ z, fun a b => ofGal_add h a.2 b.2⟩, fun a b => ofGal_smul h b.2 a⟩

include h
theorem ofGal_sub (a : z ∈ cocycles r) (b : z' ∈ cocycles r) : ofGal ρ (z - z') = ofGal ρ z - ofGal ρ z' := (ofGalL h).map_sub ⟨z, a⟩ ⟨z', b⟩

theorem ofGal_bd (v) : ofGal ρ (bd r v) = 0 := (ofGal_eq_zero h (bd_mem r v)).2 ⟨v, by simp [bd_apply, sub_mulVec]⟩

theorem exists_bd (a : z ∈ cocycles r) (a' : z' ∈ cocycles r) (e : ofGal ρ z = ofGal ρ z') : ∃ v, z = z' + bd r v := by
  rw [← sub_eq_zero, ← ofGal_sub h a a', ofGal_eq_zero h (sub_mem a a')] at e
  exact e.imp fun v e => eq_add_of_sub_eq' (funext fun g => by rw [e, bd_apply, sub_mulVec, one_mulVec])

end ArtinSoluble.L.Crys.CrystallineNaturality
