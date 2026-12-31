import GaussianModel.Arakelov.MatrixModules.AdmissibleBundleProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal
variable {τ : Scale} {O O' K ι κ ν : Type} [Ring O] [Ring O'] [Ring K] [Fintype ι] [Fintype κ]

variable (O K) in
structure Value where
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module K carrier]
  op : Oᵐᵒᵖ →+* Module.End K carrier

attribute [instance] Value.group Value.module
instance : CoeSort (Value O K) Type := ⟨Value.carrier⟩

namespace Value
variable (Q : Value O K) {Q' : Value O K} (μ : Gauge K)

@[simps] def rules {M : Type} [AddCommGroup M] [Module K M] (f : Oᵐᵒᵖ → M →ₗ[K] M) (one : ∀ m, f 1 m = m) (add : ∀ x y m, f (x + y) m = f x m + f y m)
    (mul : ∀ x y m, f (x * y) m = f x (f y m)) : Oᵐᵒᵖ →+* Module.End K M where
  toFun := f
  map_one' := LinearMap.ext one
  map_add' x y := LinearMap.ext (add x y)
  map_mul' x y := LinearMap.ext (mul x y)
  map_zero' := LinearMap.ext (by simpa using add 0 0)

abbrev pi (Q : ν → Value O K) : Value O K := ⟨∀ j, Q j, rules (fun x => .pi fun j => (Q j).op x ∘ₗ .proj j) (by simp [funext_iff]) (by simp [funext_iff]) (by simp [funext_iff])⟩
def Stable (X : Submodule K Q) : Prop := ∀ x, ∀ m ∈ X, Q.op x m ∈ X
abbrev sub {X} (h : Q.Stable X) : Value O K := ⟨X, rules (fun x => (Q.op x).restrict (h x)) (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff])⟩
variable (O) in
abbrev self : Value O O := ⟨O, (RingEquiv.moduleEndSelf O).toRingHom⟩

def Linear (Q' : Value O K) (φ : Q →ₗ[K] Q') : Prop := ∀ x m, φ (Q.op x m) = Q'.op x (φ m)

def mat : Matrix ι ν O →+ (ι → Q) →ₗ[K] ν → Q :=
  .mk' (fun f => .pi fun k => ∑ j, Q.op (.op (f j k)) ∘ₗ .proj j) fun _ _ => LinearMap.ext fun _ => funext (by simp [Finset.sum_add_distrib])

variable {f : Matrix ι κ O} {g : Matrix κ ν O}
theorem mat_apply (m k) : Q.mat g m k = ∑ j, Q.op (.op (g j k)) (m j) := by simp [mat]
@[simp] theorem mat_one [DecidableEq ι] (m) : Q.mat (1 : Matrix ι ι O) m = m := funext fun k => by rw [mat_apply, Fintype.sum_eq_single k] <;> simp +contextual
theorem mat_mat (m) : Q.mat g (Q.mat f m) = Q.mat (f * g) m := funext fun _ => by simpa [mat_apply, Matrix.mul_apply] using Finset.sum_comm
@[simp] theorem self_mat : (self O).mat g = g.vecMulLinear := LinearMap.ext fun _ => funext fun _ => mat_apply ..

variable {Q} in
theorem Linear.mat {φ} (h : Q.Linear Q' φ) (m) : φ ∘ Q.mat g m = Q'.mat g (φ ∘ m) := funext (by simp [mat_apply, h _ _])
variable {Q} in
theorem Linear.range {φ} (h : Q.Linear Q' φ) : Q'.Stable φ.range := fun _ _ ⟨_, e⟩ => ⟨_, e ▸ h ..⟩

def rank (f : Matrix ι ν O) : ℝ≥0∞ := μ (Q.mat f).range ⊥

end Value

end Arakelov
