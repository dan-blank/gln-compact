import GaussianModel.SteinbergRankThree.Frobenius.LocalAction

noncomputable section

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Hodge.Variety InnerProductSpace

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} (𝒞 : 𝓕.Classes) {X : Sys 𝓕.Fn}
  {ξ ζ : 𝒞.V.Cl} {ε : ℝ}

def turn (φ : W.pairs) : 𝒞.V.Cl →L[ℝ] 𝒞.V.Cl := (Z.exp φ.1.1)⁻¹ • 𝒞.act φ

theorem turn_apply (φ y) : turn 𝒞 φ y = (Z.exp φ.1.1)⁻¹ • 𝒞.act φ y := rfl

@[simp] theorem turn_one : turn 𝒞 1 = .id ℝ _ := ext_cls fun X x => by simp [turn_apply, 𝒞.act_cls _ x]

theorem turn_mul (φ ψ) : turn 𝒞 (φ * ψ) = turn 𝒞 ψ ∘L turn 𝒞 φ := ext_cls fun X x => by
  simp [turn_apply, 𝒞.act_cls _ x, 𝒞.act_cls _ (𝒞.finite φ x), 𝓕.move_mul, smul_smul, mul_comm]

@[simp] theorem turn_H (φ) : turn 𝒞 φ 𝒞.H = 𝒞.H := by rw [turn_apply, 𝒞.act_H, inv_smul_smul₀ (Z.exp_pos _).ne']

@[simp] theorem dot_turn (φ a b) : turn 𝒞 φ a ⬝ turn 𝒞 φ b = a ⬝ b := by
  have := Z.exp_pos φ.1.1
  simp only [turn_apply, smul_dot, dot_smul, 𝒞.dot_act]; field_simp

@[simp] theorem H_dot_turn (φ a) : 𝒞.H ⬝ turn 𝒞 φ a = 𝒞.H ⬝ a := by rw [← dot_turn 𝒞 φ 𝒞.H a, turn_H]

instance : Fact (Timelike 𝒞.H) := ⟨𝒞.timelike⟩

def rep : W.pairs →* Prim 𝒞.H →ₗᵢ[ℝ] Prim 𝒞.H :=
  have k (φ) (y : Prim 𝒞.H) : Prim.val (Prim.proj 𝒞.H (turn 𝒞 φ (Prim.val y))) = turn 𝒞 φ (Prim.val y) := by simp [Prim.val_proj]
  { toFun φ := (Prim.proj 𝒞.H ∘L turn 𝒞 φ⁻¹ ∘L Prim.val).toLinearMap.isometryOfInner fun a b => by simp [Prim.inner_eq, k]
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp [k, turn_mul] }

@[simp] theorem val_rep (φ y) : Prim.val (rep 𝒞 φ y) = turn 𝒞 φ⁻¹ (Prim.val y) := (Prim.val_proj _).trans (by simp)

attribute [irreducible] rep

end SteinbergRankThree.Descent.Representation
