import GaussianModel.MaassForms.AdicConstants.Completion.Value
import GaussianModel.MaassForms.AdicConstants.Chart

noncomputable section
namespace Maass
open Filter GaussianFoundations Matrix Adic Adic.Scalars
open scoped Kronecker

variable {σ : Scale} {ι κ : σ → Type} {k : Lin} [Tensor k]

namespace Matrices
variable {A : Type} [CommRing A] {Adm : ∀ {ι : σ → Type}, (∀ i, Matrix (ι i) (ι i) A) → Prop} (𝓜 : Matrices σ A Adm k)
  (h : ∀ c : A, Adm (ι := fun _ => Unit) fun _ => .of fun _ _ => c)

def scalars : A →+* Scalars k := Scalars.lift (.mk'
  { toFun c := 𝓜.act ((Chart.unit σ).kernel fun _ => .of fun _ _ => c)
    map_one' := 𝓜.act_unit
    map_mul' c d := by rw [← 𝓜.act_mul _ (h c) (h d)]; congr 2; ext; simp [mul_apply] }
  fun c d => 𝓜.act_add _ (h c) (h d)) fun c => by simpa using! 𝓜.on_act (.unit σ) (h c)

theorem act_scalar_smul (R : Chart ι) {c : σ → A} {a} (h : Adm (ι := fun _ => Unit) fun i => .of fun _ _ => c i) (h' : Adm a) :
    𝓜.act (R.kernel fun i => c i • a i) = 𝓜.act ((Chart.unit σ).kernel fun i => .of fun _ _ => c i) * 𝓜.act (R.kernel a) := by
  rw [← 𝓜.act_tens _ _ (by simp) h h']
  exact congrArg _ (Chart.kernel_eq (fun _ u => ((), u)) (fun _ _ _ _ _ => by rw [Chart.links_tens]; simp [Chart.Links, Chart.unit]) (by simp) (by simp))

end Matrices

namespace Adic
variable {K E : Type} [NontriviallyNormedField K] [NormedField E]

theorem bounded_scalar (c : E) : Bounded fun _ : σ => Matrix.of fun _ _ : Unit => c := bounded_iff.2 (.of_le (c := ‖c‖) (by simp))

theorem exists_norm_le_exp (σ : Scale) {W W' : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W'] [NormedSpace K W] [NormedSpace K W'] (φ : W →L[K] W') :
    ∀ᶠ i in σ.𝒰, ∀ x r, ‖x‖ ≤ r → ‖φ x‖ ≤ Real.exp (1 * σ.N i) * r :=
  (σ.tendsto_cast.eventually_ge_atTop ‖φ‖).mono fun i l _ _ => φ.le_of_opNorm_le_of_le (by linarith [Real.add_one_le_exp (1 * σ.N i)])

theorem Bounded.linear {W W' : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W'] [NormedSpace K W] [NormedSpace K W']
    {a : ∀ i, Matrix (ι i) (κ i) W} (h : Bounded a) (φ : W →L[K] W') : Bounded fun i => (a i).map φ :=
  bounded_iff.2 ((bounded_iff.1 h).mono 1 ((exists_norm_le_exp σ φ).mono fun _ l _ _ h p => l _ _ (h p)))

variable [NormedAlgebra K E]

theorem Bounded.smul_map {a : ∀ i, Matrix (ι i) (κ i) K} (h : Bounded a) (c : E) : Bounded fun i => c • (a i).map (algebraMap K E) :=
  (h.linear (.toSpanSingleton K c)).congr (.of_forall fun i => by ext; simp [Algebra.smul_def, mul_comm])

variable [CompleteSpace K] [FiniteDimensional K E] [IsUltrametricDist K] [IsUltrametricDist E]

end Adic
end Maass
