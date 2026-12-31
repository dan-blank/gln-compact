import ArtinConjecture.AllFields.Assembly.StageAnnihilator.PureTensors
import ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
noncomputable section
set_option linter.unusedSectionVars false
open Function
open scoped Classical Pointwise
namespace ArtinAllFields.Top.StageAnnihilator
open Loc
variable {Λ n : Type} [CommRing Λ] [Fintype n] [DecidableEq n] [LinearOrder n]

variable {J G V V' V₀ : Type} [Fintype J] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F : J → Type} [∀ j, NormedField (F j)]
  [∀ j, IsUltrametricDist (F j)] [∀ j, ProperSpace (F j)] {U : ∀ j, Subgroup (F j)ˣ} {D : Factors G fun j => GL n (F j)} {O : Set (G → Λ)}
  [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [AddCommGroup V₀] [Module Λ V₀]
  {ι : V →ₗ[Λ] G → Λ} {inc : V' →ₗ[Λ] V} {ι₀ : V₀ →ₗ[Λ] G → Λ}
namespace IsTens
variable (h : IsTens D (fun j => integ Λ (U j)) O ι) (hU : ∀ j, IsDeep Λ (U j))

def act : Representation Λ (J → Equiv.Perm n) V where
  toFun w := h.map h fun j => weyl Λ (U j) (w j)
  map_one' := LinearMap.ext (h.map_id fun _ => LinearMap.congr_fun weyl_one)
  map_mul' a b := LinearMap.ext fun v => by
    rw [Module.End.mul_apply, map_map]
    simp only [Pi.mul_apply, weyl_mul (hU _)]; rfl

end IsTens
end ArtinAllFields.Top.StageAnnihilator
