import GaussianModel.Arakelov.Lattices.LatticesInSpace
import GaussianModel.Arakelov.Lattices.LengthDensities
import GaussianModel.Arakelov.Lattices.KernelCokernelMass

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf Function
open Filter (atTop)
open AdditiveSheafSize (total region)
open scoped ENNReal
variable [Ground] {ι κ J J' V V' : Type} [AddCommGroup V] [Module Tame V] [AddCommGroup V'] [Module Tame V'] {μ : AdditiveSheafSize} {r : ℝ≥0∞}

def basic : Lat (J →₀ Tame) := Sieve.lat {
  maps _ := { carrier := {f | ∀ᶠ s : Finset J in atTop, ∃ m, emb (within s) ∘ₗ ofIntMatrix m = f}, zero_mem' := .of_forall fun _ => ⟨0, LinearMap.ext (by simp)⟩
              add_mem' h k := (h.and k).mono fun _ ⟨⟨m, e⟩, n, d⟩ => ⟨m + n, LinearMap.ext (by simp [← e, ← d])⟩
              neg_mem' h := h.mono fun _ ⟨m, e⟩ => ⟨-m, LinearMap.ext (by simp [← e])⟩ }
  comp {_ _ _ _ _ _ n} _ _ h := h.mono fun _ ⟨m, e⟩ => ⟨m.comp n, LinearMap.ext (by simp [← e])⟩ }

def lat (U : Submodule Tame (J →₀ Tame)) : Lat (J →₀ Tame) := basic ⊓ inside U

variable [Fintype ι] {U U' X : Submodule Tame (J →₀ Tame)} {P : Lat (J →₀ Tame)} {A : L.Sub ι} {e : ι ↪ J} {F : L.Sheaf ι}

@[gcongr] theorem lat_mono (l : U' ≤ U) : lat U' ≤ lat U := inf_le_inf_left _ (inside_mono l)
@[simp] theorem lat_top : lat (J := J) ⊤ = basic := by simp [lat]
def vec : V →+ Pieces V := (piece (⊤ : L.Sheaf Unit)).comp (.mk' (LinearMap.smulRight (.proj ())) fun _ _ => LinearMap.ext (by simp))

@[simp] theorem lift_vec (g : V →ₗ[Tame] V') (v) : lift g (vec v) = vec (g v) := Pieces.ext fun _ => map_smul g ..

end Arakelov.Lattice
