import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Topology

variable {G M : Type} [Group G] [TopologicalSpace G] [Mul M] [Add M]

def ringAutPairEmbedding (s : Subgroup (G × RingAut M)) (e : s) : G × (M → M) := (e.1.1, fun z => e.1.2 z)

@[instance_reducible] def ringAutPairTopology (s : Subgroup (G × RingAut M)) : TopologicalSpace s :=
  TopologicalSpace.induced (ringAutPairEmbedding s)
    (@instTopologicalSpaceProd _ _ _ (@Pi.topologicalSpace M (fun _ => M) (fun _ => ⊥)))

theorem continuous_ringAutPairEmbedding (s : Subgroup (G × RingAut M)) :
    @Continuous s (G × (M → M)) (ringAutPairTopology s)
      (@instTopologicalSpaceProd _ _ _ (@Pi.topologicalSpace M (fun _ => M) (fun _ => ⊥)))
      (ringAutPairEmbedding s) :=
  continuous_induced_dom

theorem continuous_apply_comp_of_discrete {X N : Type} [TopologicalSpace X] [TopologicalSpace N] [DiscreteTopology N]
    {F : X → N → N} {u : X → N} (hF : ∀ y, Continuous fun x => F x y) (hu : Continuous u) :
    Continuous fun x => F x (u x) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have h : ∀ᶠ x in nhds x0, u x = u x0 :=
    hu.continuousAt ((isOpen_discrete _).mem_nhds (Set.mem_singleton (u x0)))
  exact ((hF (u x0)).continuousAt).congr (h.mono fun x hx => by show F x (u x0) = F x (u x); rw [hx])

section
variable (s : Subgroup (G × RingAut M))

theorem continuous_ringAutPair_eval (z : M) :
    @Continuous s M (ringAutPairTopology s) ⊥ (fun e => e.1.2 z) := by
  let : TopologicalSpace M := ⊥
  let := ringAutPairTopology s
  exact (continuous_apply z).comp (continuous_snd.comp (continuous_ringAutPairEmbedding s))

theorem ringAutPair_continuous_symm_apply (z : M) :
    @Continuous s M (ringAutPairTopology s) ⊥ (fun e => e.1.2.symm z) := by
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  let := ringAutPairTopology s
  refine continuous_discrete_rng.2 fun w => ?_
  have : (fun e : s => e.1.2.symm z) ⁻¹' {w} = (fun e : s => e.1.2 w) ⁻¹' {z} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact e.1.2.apply_symm_apply z
    · rintro rfl; exact e.1.2.symm_apply_apply w
  rw [this]
  exact (continuous_ringAutPair_eval s w).isOpen_preimage _ (isOpen_discrete _)

theorem continuous_ringAutPair_fst : @Continuous s G (ringAutPairTopology s) _ (fun e => e.1.1) := by
  let : TopologicalSpace M := ⊥
  let := ringAutPairTopology s
  exact (continuous_fst.comp (continuous_ringAutPairEmbedding s) : Continuous fun e : s => (ringAutPairEmbedding s e).1)

theorem continuous_into_ringAutPairTopology {X : Type} [TopologicalSpace X] (f : X → s)
    (h1 : Continuous fun x => (f x).1.1)
    (h2 : ∀ z, @Continuous X M _ ⊥ fun x => (f x).1.2 z) :
    @Continuous X s _ (ringAutPairTopology s) f := by
  let : TopologicalSpace M := ⊥
  let := ringAutPairTopology s
  exact continuous_induced_rng.2 (show Continuous (fun x => ringAutPairEmbedding s (f x)) from h1.prodMk (continuous_pi h2))

end

section
variable (s : Subgroup (G × RingAut M))

theorem isTopologicalGroup_ringAutPairTopology [IsTopologicalGroup G] : @IsTopologicalGroup s (ringAutPairTopology s) _ := by
  let := ringAutPairTopology s
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_into_ringAutPairTopology s (fun p : s × s => p.1 * p.2) ?_ fun z => ?_
    · exact ((continuous_ringAutPair_fst s).comp continuous_fst).mul ((continuous_ringAutPair_fst s).comp continuous_snd)
    · exact continuous_apply_comp_of_discrete (F := fun (p : s × s) y => p.1.1.2 y) (u := fun p : s × s => p.2.1.2 z)
        (fun y => (continuous_ringAutPair_eval s y).comp continuous_fst) ((continuous_ringAutPair_eval s z).comp continuous_snd)
  · exact continuous_into_ringAutPairTopology s (fun p : s => p⁻¹) (continuous_ringAutPair_fst s).inv fun z => ringAutPair_continuous_symm_apply s z

end

end G
end PadicSections
