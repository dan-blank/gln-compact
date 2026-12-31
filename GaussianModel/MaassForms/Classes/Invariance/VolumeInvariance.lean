import GaussianModel.MaassForms.Classes.Invariance.Basic
import GaussianModel.MaassForms.Classes.Hull.StableHulls

noncomputable section
namespace Maass.Invariance
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Products Finset
open scoped Nat

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {ι ι' κ α : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] {𝓥 : Products Ω ι} {𝓦 : Products Ω' ι'} {t : κ ↪ ι} {e : κ ↪ ι'} {s : κ → ℝ} {a : ι → ℝ}
  {X R : ∀ n, Sys (Ω n)} {Λ Λ' : ℝ}

theorem hull_congr {𝓕 : Varieties Ω ι} (h : ∀ᶠ n in 𝓕.𝒰, X n = R n) (Λ) : 𝓕.hull X Λ = 𝓕.hull R Λ :=
  iInf_congr fun _ => 𝓕.lim_congr (h.mono fun _ h => by rw [h])

variable (f : (𝓥.overOthers t).Hom 𝓦 e s)

variable [DecidableEq ι] (onto : Function.Surjective e)
include onto

variable [Nonempty κ] [Nonempty ι] [Nonempty ι']

end Maass.Invariance
