import GaussianModel.Arakelov.ThetaMultipliers.KanExtension.ToricExtension
import GaussianModel.Arakelov.GradedModules.BaseChange

noncomputable section
namespace Arakelov.Theta
open CategoryTheory Pres GaussianVarieties
open GaussianVarieties.Heart (Bundle)

variable {G B R : Type} [AddCommGroup G] [Ring B] [Ring R] [Algebra Qbar R] {𝒯 : Graded G B} {r : ℕ} (K : Bundle R r) (ξ : 𝒯.Axes r)

variable (𝒯 R) in
structure Const where
  ring : R →+* B
  mem (t) : ring t ∈ 𝒯.deg 0

variable (c : Const R 𝒯)

def Const.diff (p : ℕ) : Matrix (K.cx.V (p + 1)) (K.cx.V p) B := (K.cx.d p).map (eval ξ c.ring)

theorem Const.has_diff (p) : Has 𝒯 ((K.tw p - K.tw (p + 1)) • ξ.unit) (c.diff K ξ p) := fun i j => eval_mem ξ c.mem (K.cx.maps p i j)

theorem Const.diff_mul (p) : c.diff K ξ (p + 1) * c.diff K ξ p = 0 := by rw [Const.diff, Const.diff, ← Matrix.map_mul, K.cx.d_d]; simp

abbrev system : Pres ξ := ⟨fun _ => K.tw 1 • ξ.unit, fun _ => K.tw 0 • ξ.unit, _, (c.has_diff K ξ 0).maps⟩

abbrev low (w : ℕ) : Pres ξ := free ξ (ι := .of (Fin (r + 1) × K.cx.V 2)) fun _ => (K.tw 2 - w) • ξ.unit

def cover (w : ℕ) : low K ξ w ⟶ system K ξ c := homMk (.of fun i j => ξ.form i.1 ^ w * c.diff K ξ 1 i.2 j)
  (fun i j => Graded.mul_mem (Graded.pow_mem (ξ.mem i.1) w) (c.has_diff K ξ 1 i.2 j) (by dsimp; module)) <| mem_null .zero <| by
    ext i j
    simpa [Matrix.mul_apply, Finset.mul_sum, mul_assoc] using congr(ξ.form i.1 ^ w * $(c.diff_mul K ξ 0) i.2 j).symm

variable {A C D Λ : Type} [Ring A] [CommRing C] [Ring D] [Ring Λ] {𝒜 : Graded G A} (𝒞 : Graded G C) {𝒟 : Graded G D}

variable (R) in
@[simps] def tensorConst : Const R (𝒞.tensor R) := ⟨Algebra.TensorProduct.includeRight.toRingHom, Graded.tmul_mem 𝒞.one_mem⟩

variable (R) in
def tensorMonomials : Monomials (𝒞.tensor R) 𝒞 where
  ring := Algebra.TensorProduct.includeLeftRingHom.codRestrict _ fun s => Subring.mem_center_iff.2 fun z =>
    z.inductionOn (motive := (Commute · (s ⊗ₜ 1))) (fun f t => (Commute.all f s).tmul (.one_right t)) fun _ _ => .add_left
  mem h := Graded.tmul_mem h 1

@[simp] theorem tensorMonomials_apply (t) : ((tensorMonomials R 𝒞).ring t).1 = t ⊗ₜ 1 := rfl

end Arakelov.Theta
