import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Defs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice

noncomputable section
namespace SteinbergRankThree.Separation
open NumberField Filter Topology

variable [Datum] {N M n : ℕ} {u f μ : Addr}

def realPart₂ : Addr →+ RealAddress := .mk' (fun u w i j => realMat u w i j) fun _ _ => by ext; simp

def addrFinitePart : Addr →+ Addr := .id _ - re.comp realPart₂

theorem size_eq (u) : size u = ‖realPart₂ u‖ := rfl
theorem addrFinitePart_apply (u) : addrFinitePart u = u - re (realPart₂ u) := rfl
theorem realMat_re (v) : realMat (re v) = fun w => .of (v w) := realMat_realAddr _
@[simp] theorem realPart₂_realAddress (v) : realPart₂ (re v) = v := realMat_re v
theorem realAddress_realPart₂ (u) : re (realPart₂ u) = Addr.realUnit • u := realAddr_realMat u
@[simp] theorem realAddress_add_addrFinitePart (u) : re (realPart₂ u) + addrFinitePart u = u := add_sub_cancel ..
theorem realPart₂_eq_zero : realPart₂ u = 0 ↔ u ∈ Addr.finite := realMat_eq_zero
@[simp] theorem realPart₂_addrFinitePart (u) : realPart₂ (addrFinitePart u) = 0 := by simp [addrFinitePart_apply]
@[simp] theorem addrFinitePart_realAddress (v) : addrFinitePart (re v) = 0 := by simp [addrFinitePart_apply]
theorem addrFinitePart_mem (u) : addrFinitePart u ∈ Addr.finite := realPart₂_eq_zero.1 (realPart₂_addrFinitePart u)
theorem re_injective : Function.Injective re := Function.LeftInverse.injective realPart₂_realAddress

@[fun_prop] theorem continuous_re : Continuous re := continuous_realAddr
@[fun_prop] theorem continuous_realPart₂₂ : Continuous realPart₂ := continuous_realMat
@[fun_prop] theorem continuous_addrFinitePart : Continuous addrFinitePart := continuous_id.sub (continuous_re.comp continuous_realPart₂₂)
@[fun_prop] theorem continuous_size : Continuous size := continuous_realPart₂₂.norm

@[simp] theorem size_re (v) : size (re v) = ‖v‖ := by simp [size_eq]
@[simp] theorem size_nonneg (u) : 0 ≤ size u := norm_nonneg _
@[simp] theorem size_zero : size 0 = 0 := by simp [size_eq]
@[simp] theorem size_neg (u) : size (-u) = size u := by simp [size_eq]
theorem mul_mem_finite (μ) (h : f ∈ Addr.finite) : μ * f ∈ Addr.finite := by simp_all [← realMat_eq_zero]
theorem mem_finite_mul (h : f ∈ Addr.finite) (μ) : f * μ ∈ Addr.finite := by simp_all [← realMat_eq_zero]
theorem addrFinitePart_mul_left (μ u) : addrFinitePart (μ * u) = μ * addrFinitePart u := by simp [addrFinitePart_apply, realAddress_realPart₂, mul_sub]
theorem addrFinitePart_mul_right (u μ) : addrFinitePart (u * μ) = addrFinitePart u * μ := by simp [addrFinitePart_apply, realAddress_realPart₂, sub_mul]
def reLeft (μ : Addr) : RealAddress →L[ℝ] RealAddress := (realPart₂.comp ((AddMonoidHom.mulLeft μ).comp re)).toRealLinearMap (continuous_realPart₂₂.comp (continuous_const.mul continuous_re))

def reRight (μ : Addr) : RealAddress →L[ℝ] RealAddress := (realPart₂.comp ((AddMonoidHom.mulRight μ).comp re)).toRealLinearMap (continuous_realPart₂₂.comp (continuous_re.mul continuous_const))

theorem reLeft_apply (μ v) : reLeft μ v = realPart₂ (μ * re v) := rfl
theorem reRight_apply (μ v) : reRight μ v = realPart₂ (re v * μ) := rfl
@[simp] theorem re_reLeft (μ v) : re (reLeft μ v) = μ * re v := by simpa [addrFinitePart_mul_left, reLeft_apply] using realAddress_add_addrFinitePart (μ * re v)
@[simp] theorem re_reRight (μ v) : re (reRight μ v) = re v * μ := by simpa [addrFinitePart_mul_right, reRight_apply] using realAddress_add_addrFinitePart (re v * μ)
@[simp] theorem reLeft_one (v) : reLeft 1 v = v := re_injective (by simp)
@[simp] theorem reRight_one (v) : reRight 1 v = v := re_injective (by simp)
@[simp] theorem reLeft_reLeft (μ ν v) : reLeft μ (reLeft ν v) = reLeft (μ * ν) v := re_injective (by simp [mul_assoc])
@[simp] theorem reRight_reRight (μ ν v) : reRight ν (reRight μ v) = reRight (μ * ν) v := re_injective (by simp [mul_assoc])
@[simp] theorem re_mem_multiples (v N) : re v ∈ Addr.multiples N :=
  Addr.mem_multiples_iff_fin.2 fun p h => by simp [show Addr.fin p h (re v) = 0 from Addr.fin_realAddr ..]

@[simp] theorem addrFinitePart_mem_lattice : addrFinitePart u ∈ Addr.lattice N ↔ u ∈ Addr.multiples N :=
  ⟨fun h => realAddress_add_addrFinitePart u ▸ add_mem (re_mem_multiples _ _) h.2, fun h => ⟨addrFinitePart_mem u, (Addr.multiples N).sub_mem h (re_mem_multiples _ _)⟩⟩

theorem lattice_le (h : N ∣ M) : Addr.lattice M ≤ Addr.lattice N := inf_le_inf_left _ (Addr.multiples_le h)

theorem exists_lattice_subset {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ N ≠ 0, ∀ v ∈ Addr.lattice N, v ∈ V :=
  (Addr.hasBasis_small.mem_iff.1 h).imp fun N k => ⟨k.1, fun v m => k.2 fun i =>
    GaussianFoundations.Ideles.small_mono dvd_rfl (by positivity) (Addr.lattice_eq_small.subset m i)⟩

theorem exists_lattice_mul (h : N ≠ 0) (μ ν : Addr) : ∃ M ≠ 0, ∀ v ∈ Addr.lattice M, μ * v * ν ∈ Addr.lattice N := by
  have o : IsOpen {v | μ * v * ν ∈ Addr.multiples N} := (Addr.isOpen_multiples h).preimage (by fun_prop)
  exact (exists_lattice_subset (o.mem_nhds (by simp))).imp fun _ k => ⟨k.1, fun v m => ⟨mem_finite_mul (mul_mem_finite _ m.1) _, k.2 v m⟩⟩

end SteinbergRankThree.Separation
