import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.TraceFormKernel
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing

noncomputable section
namespace ProPGrothendieck.SO.F
open Module ProPGrothendieck.VirtuallySolubleAction MulAction
open scoped Pointwise
section
variable {F V K : Type} [Field F] [AddCommGroup V] [Module F V] [Group K]
def trF {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) (l : List R) (v : M) : M := l.foldr (fun a v => f v - a • v) v
variable [CharZero F] [FiniteDimensional F V] [Nontrivial V] {ρ : K →* End F V}
end
variable {F V Γ : Type} [Field F] [AddCommGroup V] [Module F V] [Group Γ] [MulSemiringAction Γ F] [DistribMulAction Γ V] [SMulDistribClass Γ F V] {D : Subgroup Γ} (tv : ∀ d ∈ D, ∀ f : F, d • f = f)
variable (Γ) in
abbrev trS (W : Submodule F V) : Subgroup Γ := stabilizer Γ (W : Set V)
variable [FiniteDimensional F V]
variable [CharZero F] [D.Normal] {S : Set Γ} (sD : S ⊆ D) (cl : ∀ W : Submodule F V, S ⊆ trS Γ W → D ≤ trS Γ W) (nl : ∀ c ∈ ⁅D, D⁆, ∃ n, ∀ v : V, trF (c • ·) (List.replicate n (1 : F)) v = 0)
  (sp : ∀ e ∈ S, ∃ l : List F, ∀ v : V, trF (e • ·) l v = 0)
include tv sD cl nl sp
end ProPGrothendieck.SO.F
