import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.L.Rep.Shear
open Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {G H Γ Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] [IsAdicComplete (maximalIdeal Λ') Λ']
  {E : Edge p G} {E' : Edge p H} {E₀ : Edge p Γ} {γ : G →ₜ* Γ} {φ : G →ₜ* H} (h : E.IsHom E₀ γ)

variable (E Λ) in
theorem p_mem : (p : E.𝔸 Λ) ∈ E.𝕀 Λ := map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) p ▸ Ideal.mem_map_of_mem _ (E.natCast_mem_I Λ)

local instance pComplete : PComplete p (E.𝔸 Λ) := .of_mem _ (p_mem Λ E)
local instance complete : IsAdicComplete (adicIdeal G (E₀.𝕀 Λ)) (Iwasawa (E₀.𝔸 Λ) G) := Iwasawa.isAdicComplete G _ (p_mem Λ E₀)

theorem meas_ext {A : Type} [CommRing A] [IsLocalRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
    (F F' : Iwasawa Λ G →+* Iwasawa A H) (m : ∀ g, aug A H (F (of Λ g)) - 1 ∈ maximalIdeal A)
    (c : ∀ a, F (algebraMap Λ _ a) = F' (algebraMap Λ _ a)) (o : ∀ g, F (of Λ g) = F' (of Λ g)) (a) : F a = F' a :=
  RingHom.congr_fun (ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (fun g u => m g (by simpa using u.map (aug A H))) c o) a

variable (k : E.IsHom E' φ) (f : Λ →+* Λ') [IsLocalHom f]

theorem map_const (a : Λ) : Edge.map k f (algebraMap Λ _ a) = algebraMap Λ' _ (f a) := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.map_algebraMap, mapCoeff_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

variable {η : G →* Λˣ} (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)

theorem twist_const (a : Λ) : E.twist η hη (algebraMap Λ _ a) = algebraMap Λ _ a := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.twist_algebraMap, AlgEquiv.commutes]

theorem twist_univ (g) : E.twist η hη (E.univ Λ g) = algebraMap Λ _ (η g) * (E.univ Λ g).1 := by
  rw [Edge.coe_univ, Edge.twist_algebraMap, twist_of, map_mul, ← IsScalarTower.algebraMap_apply]

theorem twist_mem {x} (m : x ∈ E.𝕀 Λ) : E.twist η hη x ∈ E.𝕀 Λ := by simpa using add_mem (E.twist_sub_mem η hη x) m

theorem twist_map {η' : H →* Λ'ˣ} (hη') (e : ∀ g, η' (φ g) = f (η g)) (x) : E'.twist η' hη' (Edge.map k f x) = Edge.map k f (E.twist η hη x) := by
  refine RingHom.congr_fun (Bdry.hom_ext (E'.𝕀 Λ') (F := (E'.twist η' hη').comp (Edge.map k f))
    (F' := (Edge.map k f).comp (E.twist η hη)) (fun a m => twist_mem _ ?_) fun a => ?_) x
  · rw [Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (k.I_le f m)
  simp only [RingHom.comp_apply, Edge.map_algebraMap, Edge.twist_algebraMap]
  exact congrArg _ (meas_ext ((Edge.twist₀ η' hη').comp ((push Λ' φ).toRingHom.comp (mapCoeff G f)))
    ((push Λ' φ).toRingHom.comp ((mapCoeff G f).comp (Edge.twist₀ η hη))) (fun g => by simpa using hη' (φ g)) (by simp) (by simp [e]) a)

theorem twist_one (e : ∀ g, η g = 1) (x) : E.twist η hη x = x := by
  refine RingHom.congr_fun (Bdry.hom_ext (E.𝕀 Λ) (F := E.twist η hη) (F' := .id _) (fun a m => twist_mem _ (Ideal.mem_map_of_mem _ m)) fun a => ?_) x
  rw [Edge.twist_algebraMap]
  exact congrArg _ (meas_ext (Edge.twist₀ η hη) (.id _) (fun g => by simpa using hη g) (by simp) (by simp [e]) a)

end ArtinSoluble.L.Rep.Shear
