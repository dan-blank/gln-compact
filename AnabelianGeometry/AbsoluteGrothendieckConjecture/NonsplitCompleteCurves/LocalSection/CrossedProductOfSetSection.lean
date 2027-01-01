import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.InertiaHypotheses

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

variable (π : E →* Γ) (hπ : Continuous π) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) {g : ℕ}
  (a b : Fin g → (⊤ : Subgroup π.ker))
  (h : (GalHypS p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ)
  (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (h3 : G3 ≤ Γ)
  (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (s : Γ → E) (hsc : Continuous s) (hs : ∀ σ : Γ, π (s σ) = σ)
  (hs1 : s 1 = 1)
  (hsH : ∀ σ τ : G3, (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (τ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p →
    s (Subgroup.inclusion h3 σ * Subgroup.inclusion h3 τ) =
      s (Subgroup.inclusion h3 σ) * s (Subgroup.inclusion h3 τ))
  (hsρ : ∀ (τ : InertiaOfOpenSubgroup p G3) (σ : G3), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) →
    ∀ f : π.ker, ((ρ τ f : π.ker) : E) = s (Subgroup.inclusion h3 σ) * f * (s (Subgroup.inclusion h3 σ))⁻¹)
  (hH : H2E p π a b) (hWE : KernelHomologyHodgeTateZeroOne p π)

theorem continuous_galois_subgroup_inclusion {G3 Γ : Subgroup (padicAbsGaloisGroup p)} (h3 : G3 ≤ Γ) : Continuous (Subgroup.inclusion h3) :=
  Continuous.subtype_mk continuous_subtype_val _



end

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
