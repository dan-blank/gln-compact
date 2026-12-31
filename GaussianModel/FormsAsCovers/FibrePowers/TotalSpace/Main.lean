import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Exponents
import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Maps
import GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Main
import GaussianModel.FormsAsCovers.Sheaf.GenericFibre.Defs

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent QuaternionForms
open Grand.Variety (late ev od HasPoints Consts)
open Grand.Volume (Exact)
open Grand.Chow (of)
open Exponents (both part)
open scoped Grand.Volume

variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₁ : SubField F} {k₀ k : SubField Ω} [Exact k₁] [Exact k₀] [Exact k]
  {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {φ₁ : Flow k₁} {φ₀ : Flow k₀} {φ : Flow k} {g : J' → J}

theorem IsRatio.baseChange {K K' E : Type} [OpField K] [OpField K'] [AddCommGroup E] [Module ℚ E] {j : K →ₒ K'} {X : Variety.Pads K E} {Y} {s} (h : IsRatio X {s})
    (b : BaseChange j X Y) : IsRatio Y {b.hom s} := fun ε e => (h ε e).imp fun D => .imp_right fun h => h.mono fun i ⟨σ, m, u, g, y, n, h⟩ => by
  have map {A x} := Variety.map_mem_span (T := A) (x := x) j.toRingHom b.hom.toRingHom.toAddMonoidHom (by simp [b.const])
  obtain ⟨x, k, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h s rfl)
  refine ⟨b.hom σ, by simpa [b.pad, Set.image_union, Set.singleton_one] using map m, u.map _, g, b.hom y, by simpa, ?_⟩
  rintro _ rfl
  exact Submodule.mem_sup.2 ⟨b.hom x, by simpa [b.pad, Set.image_image] using map k, _, ⟨b.hom w, rfl⟩, by simpa using congrArg b.hom e⟩

variable (g) in
structure Fibration (𝓑 : Compositum (fun b => 𝓕 (g b)) φ₁) (𝓧 : Compositum 𝓕 φ₀) (𝓨 : Compositum 𝓕 φ) extends Link g 𝓑 𝓧 where
  emb_eq : 𝓨.emb = 𝓧.emb
  flow_eq : φ.emb = φ₀.emb
  flow (t : ℝ) : 0 < t → ∀ A : F.Sub Unit, σ (φ₁.emb t A) = φ₀.emb t (σ A)
  range {ι : Type} [Finite ι] {X : Ω.Sub ι} : k X ↔ ∃ A, σ A = X
  le : k₀ ≤ k
  of_const {ι : Type} [Finite ι] {A : F.Sub ι} : k₀ (σ A) → k₁ A

namespace Fibration
variable {𝓑 : Compositum (fun b => 𝓕 (g b)) φ₁} {𝓧 : Compositum 𝓕 φ₀} {𝓨 : Compositum 𝓕 φ} (L : Fibration g 𝓑 𝓧 𝓨) {R : ∀ j, (𝓕 j).Ruler}
  (𝓢₁ : 𝓑.smallness.Stable late (𝓑.ruler fun b => R (g b))) (𝓢₀ : 𝓧.smallness.Stable late (𝓧.ruler R)) (𝓢 : 𝓨.smallness.Stable late (𝓨.ruler R))
  {i : J'} {e d : ℕ} (e₁ : 𝓢₁.D = e) (e₀ : 𝓢₀.D = (e + d : ℕ)) (e₂ : 𝓢.D = d) (e0 : 0 < e) (d0 : 0 < d) (full : (𝓕 (g i)).d = e) (base : 𝓧.HasBase (g i) d)
include L e0 d0 full base

local notation "K" => Op k₀.lin

variable [HasPoints (Op k₁.lin) (Op F)] [HasPoints (Op k₀.lin) (Op Ω)] [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op F)] [Algebra ℚ (Op Ω)] [Consts (Op k₀.lin) (Op k.lin)]

end Fibration
end FormsAsCovers.Powers
