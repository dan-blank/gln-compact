import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace GT.Bd
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜]
structure Fam {V : Type} (C : V → G2 𝕜 → ℂ) (d : M2 𝕜 → V → V) : Prop where
  cont : ∀ v, Continuous (C v)
  der : ∀ v X h, HasDerivAt (fun t : ℝ => C v (h * matrixExpGL X t)) (C (d X v) h) 0
  lin : ∀ v h, ∃ L : M2 𝕜 →ₗ[ℝ] ℂ, ∀ X, C (d X v) h = L X
variable (𝕜) in
abbrev bs := Module.finBasis ℝ (MM 𝕜)
def rc (i : Fin (Module.finrank ℝ (MM 𝕜))) : MM 𝕜 →L[ℝ] ℂ := Complex.ofRealCLM ∘L LinearMap.toContinuousLinearMap ((bs 𝕜).coord i)
variable {V : Type} {C : V → G2 𝕜 → ℂ} {d : M2 𝕜 → V → V}
variable (C d) in
def Lv (v : V) (h : G2 𝕜) : MM 𝕜 →L[ℝ] ℂ := ∑ i, C (d (Matrix.of (bs 𝕜 i)) v) h • rc i
def rm (y : MM 𝕜) : MM 𝕜 →L[ℝ] MM 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun z a b => (Matrix.of z * Matrix.of y) a b
    map_add' := fun z z' => funext₂ fun a b => by
      show ((Matrix.of z + Matrix.of z') * Matrix.of y) a b = _
      rw [Matrix.add_mul]; rfl
    map_smul' := fun c z => funext₂ fun a b => by
      show ((c • Matrix.of z) * Matrix.of y) a b = _
      rw [Matrix.smul_mul]; rfl }
end GT.Bd
