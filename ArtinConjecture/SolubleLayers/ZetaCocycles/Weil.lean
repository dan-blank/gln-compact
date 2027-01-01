import ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.LocalGroups
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists

noncomputable section
namespace ArtinSoluble.Z
open Filter Topology
open LocalCorrespondence.LF (deg)
variable {p : ℕ} [hp : Fact p.Prime]

structure Weil (k : IntermediateField ℚ Qb) [NumberField k] (v : QPlace) (w : RamanujanSelberg.Pl k) where
  i : Qb →+* (LocalCorrespondence.lf w).Kb
  θ : (LocalCorrespondence.lf w).W →* GQ
  isOver : RegularReciprocity.St.Over w i
  img : ∀ u, RegularReciprocity.St.IsWeilGroupImage i u (θ u)
  mem : ∀ u, θ u ∈ v.D ⊓ k.fixingSubgroup
  dense : ∀ g ∈ v.D ⊓ k.fixingSubgroup, g ∈ closure (Set.range θ)
  inertia : ∀ s ∈ v.I ⊓ k.fixingSubgroup, ∃ u, deg u = 0 ∧ θ u = s
  frob : ∀ u, deg u = -1 → IsFrob k.fixingSubgroup v (θ u)
  smooth : ∀ U : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, ∃ O : OpenSubgroup GQ, ∀ u, deg u = 0 → θ u ∈ O → U.ρ u = 1

namespace Weil

set_option maxHeartbeats 600000 in
theorem nonempty (k : IntermediateField ℚ Qb) [NumberField k] (v : QPlace) : Nonempty (Weil k v (WeilDeligneTheory.ptP k inferInstance v.ideal v.isMaximal).v) := by
  let x := WeilDeligneTheory.ptP k inferInstance v.ideal v.isMaximal
  obtain ⟨⟨_, _, _, i, alg, _, θ, eq, dg, _, sm⟩, h, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at h; subst h
  dsimp only at hc; subst hc
  have d : ∀ u, WeilDeligneTheory.IsDeg k v.ideal (θ u) (deg u) := fun u => dg u ▸ WeilDeligneTheory.isDeg_deg (k := k) (P := v.ideal) (θ u).2
  refine ⟨i, (Subgroup.subtype _).comp θ.toMonoidHom, alg, eq, fun u => (ArtinSoluble.C.Zeta.ArtinReciprocity.D_eq k v).ge (WeilDeligneTheory.weilGroup_le_loc (k := k) (P := v.ideal) (θ u).2), fun g hg => ?_, fun s hs => ?_,
    fun u h => ArtinSoluble.C.Zeta.ArtinReciprocity.isFrob (h ▸ d u), fun U => ?_⟩
  · exact map_mem_closure continuous_subtype_val (ArtinSoluble.C.Zeta.ArtinReciprocity.dense_W x ⟨g, (ArtinSoluble.C.Zeta.ArtinReciprocity.D_eq k v).le hg⟩)
      (Set.forall_mem_range.2 (θ.surjective.forall.2 fun u => ⟨u, rfl⟩))
  · obtain ⟨u, hu⟩ := θ.surjective ⟨s, WeilDeligneTheory.localInertiaGroup_le_weilGroup (k := k) (P := v.ideal) hs⟩
    exact ⟨u, (dg u).symm.trans (by rw [hu]; exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (k := k) (P := v.ideal) hs), congrArg Subtype.val hu⟩
  · obtain ⟨N, _, h⟩ := (sm 1 U.ρ).1 U.smooth
    exact ⟨⟨_, N.fixingSubgroup_isOpen⟩, fun u a b => (congrArg U.ρ (θ.symm_apply_apply u)).symm.trans <|
      h (θ u) ((WeilDeligneTheory.isDeg_zero (k := k) (P := v.ideal)).1 (a ▸ d u)) b⟩

variable {k : IntermediateField ℚ Qb} [NumberField k] {v : QPlace} {w : RamanujanSelberg.Pl k} (W : Weil k v w) {Φ : (LocalCorrespondence.lf w).W}

end Weil
end ArtinSoluble.Z
