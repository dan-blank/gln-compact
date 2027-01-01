import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.GlobalTwists
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Laurent
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.DworkCongruence
import ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Divisibility
import ArtinConjecture.SolubleLayers.ZetaCocycles.Ramified

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Fam.Tr
open IsLocalRing Filter Topology
open Iwasawa hiding twist
variable {p : ℕ} [hp : Fact p.Prime] {G H O A A₁ U : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing O] [PComplete p O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁]
  [CommRing U] [IsLocalRing U] [IsNoetherianRing U] [PComplete p U] [IsAdicComplete (maximalIdeal U) U] {E : Edge p G} {E' : Edge p H}

def oW (C : Coef p) : C.O →+* C.WW := (((algebraMap ℂ_[p] (Ultra ℂ_[p])).comp (algebraMap _ _)).comp C.O.subtype).codRestrict _ fun o =>
  C.mem_ultralimitRing.2 ⟨_, fun _ => Coef.Oc_le_Br ⟨o, o.2, rfl⟩, .const _⟩

theorem map_mem {φ} (h : E.IsHom E' φ) (j : A₁ →+* A) [IsLocalHom j] : E.𝕀 A₁ ≤ (E'.𝕀 A).comap (Edge.map h j) :=
  Ideal.map_le_iff_le_comap.2 fun a m => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (h.I_le j m)

theorem spec_twist (j : A₁ →+* A) [IsLocalHom j] {η : G →* A₁ˣ} {η' : G →* Aˣ} (h h') (e : ∀ g, j (η g) = η' g) :
    (E.spec j).comp (E.twist η h) = (E.twist η' h').comp (E.spec j) := by
  refine Bdry.hom_ext (E.𝕀 A) (fun a m => map_mem E.isHom_id j
    ((Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem _ m)).1 (E.twist_sub_mem η h _))) fun a => ?_
  have mp := PComplete.mem_maximalIdeal p A
  have := isAdicComplete G _ mp
  have key (u : Iwasawa A₁ G ≃ₐ[A₁] Iwasawa A₁ G) (v : Iwasawa A G ≃ₐ[A] Iwasawa A G) (k : ∀ g, mapCoeff G j (u (of _ g)) = v (of _ g)) :
      mapCoeff G j (u a) = v (mapCoeff G j a) := v.symm_apply_eq.1 <| .symm <| RingHom.congr_fun
    (ringHom_ext' (F := mapCoeff G j) (F' := v.symm.toAlgHom.toRingHom.comp ((mapCoeff G j).comp u.toAlgHom.toRingHom)) _ (natCast_mem_adicIdeal G mp)
      (by simpa using of_sub_one_mem_adicIdeal (G := G) (maximalIdeal A)) (by simp) (by simp [k])) a
  simp only [RingHom.comp_apply, Edge.twist_algebraMap, Edge.map_algebraMap, push_id]
  exact congrArg _ (key _ _ (by simp [e]))

variable {S Z 𝓛 : Set (Place p)} {C : Coef p}

variable (β : U →+* A) (i : C.WW →+* A) 

end ArtinSoluble.L.Fam.Tr
