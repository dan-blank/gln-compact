import Mathlib
import ForMathlib.Compatibility.MemLp
open TensorProduct
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
variable {k A B B' ν : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [Module.Finite k A] [Fintype ν] [DecidableEq ν]

def co (μ : A →ₗ[k] k) : A ⊗[k] B →ₗ[k] B := lift (LinearMap.lsmul k B ∘ₗ μ)
@[simp] theorem co_tmul (μ : A →ₗ[k] k) (a) (b : B) : co μ (a ⊗ₜ b) = μ a • b := rfl

variable (A) in
def tm (f : B →ₐ[k] B') : A ⊗[k] B →ₐ[A] A ⊗[k] B' := Algebra.TensorProduct.map (.id A A) f
@[simp] theorem tensorMap_tmul₃ (f : B →ₐ[k] B') (a b) : tm A f (a ⊗ₜ b) = a ⊗ₜ f b := rfl
theorem coord_tensorMap (f : B →ₐ[k] B') (μ x) : co μ (tm A f x) = f (co μ x) := by induction x <;> simp [*]

variable (k A) in
class Aug where
  r : A →ₐ[k] k
  nil : ∀ a, r a = 0 → IsNilpotent a

variable [R : Aug k A]

structure Cut (I J : Ideal A) (μ : A →ₗ[k] k) (ϑ : A) : Prop where
  small : ∀ x ∈ I, ∀ a, μ (a * x) = R.r a * μ x
  mem : ϑ ∈ I
  one : μ ϑ = 1
  ker : ∀ x ∈ I, μ x = 0 → x ∈ J

theorem Cut.mul {I J μ ϑ} (h : Cut I J μ ϑ) (a) : μ (ϑ * a) = R.r a := by rw [mul_comm, h.small _ h.mem, h.one, mul_one]

variable (k) in
theorem devissage (P : Ideal A → Prop) (I : Ideal A) (h : P I) (step : ∀ I' ≤ I, ∀ J (μ : A →ₗ[k] k) ϑ, Cut I' J μ ϑ → P I' → P J) : P ⊥ := by
  have : IsArtinianRing A := .of_finite k A
  induction I using WellFoundedLT.induction with | _ I ih
  by_cases l : I ≤ RingHom.ker R.r • I
  · rwa [← Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ I (IsNoetherian.noetherian I) l fun a h => Ideal.radical_le_jacobson (R.nil a h)]
  obtain ⟨ϑ, m, n⟩ := SetLike.not_le_iff_exists.1 l
  obtain ⟨μ, z, one⟩ := LinearMap.exists_extend_of_notMem (p := (RingHom.ker R.r • I).restrictScalars k) 0 n (1 : k)
  have s (x) (hx : x ∈ I) (a) : μ (a * x) = R.r a * μ x := by
    have : μ ((a - algebraMap k A (R.r a)) * x) = 0 := LinearMap.congr_fun z ⟨_, Ideal.mul_mem_mul (by simp) hx⟩
    simpa [sub_mul, ← Algebra.smul_def, sub_eq_zero] using this
  let J : Ideal A := ⟨(I.restrictScalars k ⊓ LinearMap.ker μ).toAddSubmonoid, fun a x h =>
    ⟨I.mul_mem_left a h.1, (s x h.1 a).trans (mul_eq_zero_of_right _ h.2)⟩⟩
  have lt : J < I := SetLike.lt_iff_le_and_exists.2 ⟨fun _ h => h.1, ϑ, m, fun h => one_ne_zero (one.symm.trans h.2)⟩
  exact ih J lt (step I le_rfl J μ ϑ ⟨s, m, one, fun _ a b => ⟨a, b⟩⟩ h) fun I' l => step I' (l.trans lt.le)

def rd : A ⊗[k] B →ₐ[k] B := Algebra.TensorProduct.productMap ((Algebra.ofId k B).comp R.r) (.id k B)
@[simp] theorem rd_tmul_eq_smul (a) (b : B) : rd (a ⊗ₜ[k] b) = R.r a • b := (Algebra.smul_def _ _).symm
@[simp] theorem rd_smul_eq_smul_rd (a) (x : A ⊗[k] B) : rd (a • x) = R.r a • rd x := by induction x <;> simp [smul_tmul', mul_smul, *]
@[simp] theorem residue_tensorMap (f : B →ₐ[k] B') (x) : rd (tm A f x) = f (rd x) := by induction x <;> simp [*]

end ArtinSoluble.L.Crys.CrystallineLifts
