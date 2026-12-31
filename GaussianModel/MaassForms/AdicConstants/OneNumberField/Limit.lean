import GaussianModel.MaassForms.AdicConstants.OneNumberField.FiniteStage
import GaussianModel.Foundations.Cube.Main

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit NumberField IsDedekindDomain Filter Topology Lin.Sub Equiv

structure WideFirst (K : Type) [Field K] [NumberField K] (L : Lin) [Ranked L] [Degrees L] extends FirstWorld K L, Kernels K (AddMonoid.End L.M) where
  mat_eq : mat = toKernels.large
  index_eq (g) : index g = act fun _ => .index g
  act_morphism {I k D} : Good I k → Small (fun n => .of (k n)) D → IsMorphism (act k) (Finsupp.linearCombination ℝ div D)
  commuteGateAct {I k} (γ) : Good I k → Commute (gate γ) (act k)
  act_q {I k} : Good I k → ∀ ξ t, ∀ x ∈ q ξ t, (fun i => act k (x i)) ∈ q ξ t

variable {K : Type} [Field K] [NumberField K] {C D : ℝ} {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {T : I → Finset Site} {S : I → Finset (HeightOneSpectrum (𝓞 K))} (W : ∀ i, WideStage (T i) (S i) C D) (hD : 0 < D)
  (hT : ∀ J, ∀ᶠ i in 𝒰, J ⊆ T i) (hS : Tendsto S 𝒰 atTop)

end Maass.First
