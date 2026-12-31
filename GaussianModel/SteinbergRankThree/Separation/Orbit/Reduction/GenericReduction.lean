import GaussianModel.SteinbergRankThree.Separation.Defs
import GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.SmallKernels

noncomputable section
namespace SteinbergRankThree.Separation.Orbit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface.Ground.Tiny

variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ}

def _root_.SteinbergRankThree.Separation.Val.toPoint (P : Val K) : Galois.Point K P.L.Res := .comp RankTwoForms.ValuedField.red P.emb.toPoint

variable (K) in
def sound : Filter (Val K) := ⨅ (ι : Type) (_ : Finite ι) (X : K.Sub ι) (Y), (𝓝 (rk (X ⊓ Y))).comap fun P => rk (P.toPoint X ⊓ P.toPoint Y)

variable [Datum] [Complete K] {Z : Flow} {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) {V : Set 𝔾} {b : ℝ}

def down : PartialFieldEmb 𝓜.v.const K := 𝓜.const.exists_inverse.choose.restrict 𝓜.const_eq.le

@[simp] theorem down_const (X : K.Sub ι) : down 𝓜 (𝓜.const X) = X := 𝓜.const.exists_inverse.choose_spec X

variable {𝓜}

theorem const_down {X : 𝓜.Fn.Sub ι} (c : 𝓜.v.const X) : 𝓜.const (down 𝓜 X) = X := by
  obtain ⟨X, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le c); rw [down_const]

def kernel (p : 𝓜.v.Tiny V b) (y : CMPoint) : K.Sub Unit := down 𝓜 (p.T.K (𝓜.cm y) p.ψ)

@[simp] theorem const_kernel (p : 𝓜.v.Tiny V b) (y) : 𝓜.const (kernel p y) = p.T.K (𝓜.cm y) p.ψ := const_down (𝓜.rational y _ p.mem _)

def kernels (p : ι → 𝓜.v.Tiny V b) (y : CMPoint) : K.Sub (ι × Unit) := .pi fun i => kernel (p i) y

@[simp] theorem const_kernels (p : ι → 𝓜.v.Tiny V b) (y) : 𝓜.const (kernels p y) = block p (𝓜.cm y) := by simp [kernels, Frame.block]

variable {Y Y' : CMPoint → K.Sub ι}

variable (v : V ∈ 𝓝 1) (b)
include v

end SteinbergRankThree.Separation.Orbit
