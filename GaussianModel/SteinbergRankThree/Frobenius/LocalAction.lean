import GaussianModel.SteinbergRankThree.Frobenius.Defs
import GaussianModel.SteinbergRankThree.Frobenius.LatticeCalculus
import GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Main
import GaussianModel.SteinbergRankThree.Frobenius.LightCone
import GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Frobenius Matrix
open scoped MatrixGroups
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {X Y : Sys 𝓕.Fn}

namespace Functions

theorem move_mul (φ ψ) (X) : 𝓕.move (φ * ψ) X = 𝓕.move ψ (𝓕.move φ X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [Action.mul_apply]

@[simp] theorem move_one (X) : 𝓕.move 1 X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [Action.one_apply]

variable (W) in
def _root_.SteinbergRankThree.Frobenius.ofG : G →* W.pairs :=
  ((MonoidHom.inr Z Addrˣ).comp G.subtype).codRestrict _ fun g => W.mem_pairs.2 ⟨1, one_mem _, by simpa using (mem_G.1 g.2).symm⟩

@[simp] theorem _root_.SteinbergRankThree.Frobenius.val_ofG (g) : (ofG W g).1 = (1, g.1) := rfl

end Functions

namespace Frobenius
variable (𝒞 : 𝓕.Classes) (x : Prime W)

namespace Prime

def unif : Unif x.p := ⟨x.ϖ, x.norm_ϖ⟩

theorem zpow_injective : Function.Injective fun j : ℤ => x.ϖ ^ j := fun i j h => by
  have p : (1 : ℝ) < x.p := mod_cast x.prime.out.one_lt
  have := congrArg (fun u : ℚ_[x.p]ˣ => ‖u.1‖) h
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow, x.norm_ϖ, _root_.inv_zpow, _root_.inv_inj] at this
  exact zpow_right_injective₀ (by linarith) p.ne' this

def order (g : x.unif.group) : ℤ := g.2.choose

theorem zpow_order (g : x.unif.group) : x.ϖ ^ x.order g = g.1.det := g.2.choose_spec

theorem order_eq {g : x.unif.group} {j : ℤ} (h : g.1.det = x.ϖ ^ j) : x.order g = j := x.zpow_injective ((x.zpow_order g).trans h)

theorem det_firstGL (u : ℚ_[x.p]ˣ) : (firstGL u).det = u := by ext; simp [firstGL, Fin.prod_univ_three]

theorem pair_mem (g : x.unif.group) : (x.θ ^ x.order g, x.s.gl g) ∈ W.pairs := by
  have d : ((firstGL x.ϖ ^ x.order g)⁻¹ * g.1).det = 1 := by simp [det_firstGL, zpow_order]
  convert mul_mem (zpow_mem x.mem (x.order g)) (ofG W (x.s.sl ⟨_, congrArg Units.val d⟩)).2 using 1
  refine Prod.ext (by simp) ?_
  show _ = x.s.gl (firstGL x.ϖ) ^ x.order g * x.s.gl _
  rw [← map_zpow, ← map_mul]
  exact congrArg x.s.gl ((mul_inv_cancel_left (firstGL x.ϖ ^ x.order g) _).symm.trans (congrArg _ (Units.ext rfl)))

def pair : x.unif.group →* W.pairs := .mk' (fun g => ⟨_, x.pair_mem g⟩) fun g h => Subtype.ext <| by
  simp [x.order_eq (g := g * h) (j := x.order g + x.order h) (by simp [_root_.zpow_add, zpow_order]), _root_.zpow_add]

theorem val_pair (g) : (x.pair g).1 = (x.θ ^ x.order g, x.s.gl g) := rfl

theorem scale_eq (g) : x.unif.scale g = ((x.p : ℝ) ^ x.order g)⁻¹ := by
  show ‖g.1.det.1‖ = _
  rw [← zpow_order, Units.val_zpow_eq_zpow_val, norm_zpow, x.norm_ϖ, _root_.inv_zpow]

def toG {g} (h : g ∈ x.unif.K) : G := x.s.sl ⟨g.1, congrArg Units.val (Unif.det_of_mem h)⟩

theorem val_toG {g} (h : g ∈ x.unif.K) : (x.toG h).1 = x.s.gl g := congrArg x.s.gl (Units.ext rfl)

end Prime

def LocalActionSystems (_ : Prime W) : Type := 𝒞.good

instance : CommMonoid (LocalActionSystems 𝒞 x) := inferInstanceAs (CommMonoid 𝒞.good)

instance : MulDistribMulAction x.unif.group (LocalActionSystems 𝒞 x) where
  smul g X := ⟨𝓕.move (x.pair g)⁻¹ X.1, Functions.Classes.Good.move X.2 _⟩
  one_smul X := Subtype.ext (show 𝓕.move _ X.1 = _ by simp)
  mul_smul g h X := Subtype.ext (show 𝓕.move _ X.1 = 𝓕.move _ (𝓕.move _ X.1) by rw [map_mul, _root_.mul_inv_rev, 𝓕.move_mul])
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ X Y := Subtype.ext (map_mul _ X.1 Y.1)

variable {𝒞 x}

theorem LocalActionSystems.val_smul (g : x.unif.group) (X : LocalActionSystems 𝒞 x) : (g • X).1 = 𝓕.move (x.pair g)⁻¹ X.1 := rfl

theorem LocalActionSystems.good (X : LocalActionSystems 𝒞 x) : 𝒞.Good X.1 := X.2

theorem InForwardCone.act {a} (h : InForwardCone a) (φ) : InForwardCone (𝒞.act φ a) := by
  rw [inForwardCone_iff 𝒞.timelike] at h ⊢
  have p : 0 < Z.exp φ.1.1 := Real.exp_pos _
  refine ⟨𝒞.dot_act φ a a ▸ mul_nonneg (sq_nonneg _) h.1, nonneg_of_mul_nonneg_right ?_ p⟩
  rw [← smul_dot, ← 𝒞.act_H, 𝒞.dot_act]; exact mul_nonneg (sq_nonneg _) h.2

variable (𝒞 x)

end Frobenius
end
end SteinbergRankThree
