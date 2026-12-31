import Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
open NumberField Filter Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis
theorem CycExt.cyclicExtensionNormCharacter_of_cycExt (gr : GlobRec) {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s σ η}
    (C : CycExt k k' d s σ η) (hd : d.Prime) : CyclicExtensionNormCharacter k k' d σ η := by
  obtain ⟨le, mem, res, ⟨ξ, hξ, hs⟩, χ, hχ, hη⟩ := C
  have : NeZero d := ⟨hd.ne_zero⟩
  have pw : ∀ (j : ℕ) (a : k'), ((σ ^ j) a : Qb) = (s ^ j) a := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun a => by rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]; exact res _
  have gm : ∀ {L : Fld} {g : G}, g ∈ Gal L ↔ ∀ x ∈ L, g x = x := IntermediateField.mem_fixingSubgroup_iff _ _
  refine ⟨le, fun a => ⟨fun h => ?_, fun h => Subtype.ext ((res a).trans (gm.1 mem _ h))⟩, ?_, fun a => ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup k]
    intro (g : Gal k)
    let j := (ξ g).toAdd.val
    have : ξ ((⟨s, mem⟩ ^ j)⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, map_pow, hs, ← ofAdd_nsmul]; simp [j]
    have e := gm.1 ((hξ _).1 this) a a.2
    have e2 : (s ^ j) a = a := MulAction.mem_stabilizer_iff.1 (pow_mem (S := MulAction.stabilizer G (a : Qb))
      (MulAction.mem_stabilizer_iff.2 ((res a).symm.trans (congrArg _ h))) j)
    apply (s ^ j)⁻¹.injective
    exact e.trans ((AlgEquiv.symm_apply_eq _).2 e2.symm).symm
  · rw [← ZMod.addOrderOf_one d, ← orderOf_ofAdd_eq_addOrderOf, ← hs, orderOf_eq_orderOf_iff]
    intro j
    rw [← map_pow, hξ, gm]
    exact ⟨fun h x hx => (pw j ⟨x, hx⟩).symm.trans (by rw [h]; rfl),
      fun h => RingEquiv.ext fun x => Subtype.ext ((pw j x).trans (h _ x.2))⟩
  · have o : IsOpen (Gal k' : Set G) := IntermediateField.fixingSubgroup_isOpen k'
    have c : Continuous χ := continuous_of_continuousAt_one χ (by
      refine (continuousAt_const (y := 1)).congr ?_
      filter_upwards [(o.preimage continuous_subtype_val).mem_nhds (one_mem (Gal k'))] with g hg
      exact ((hχ g).2 hg).symm)
    obtain ⟨g, hg⟩ := WeilDeligneTheory.F.toAb_surj (globalArtinMap₂ k a)
    have e : η.χ a = (χ g)⁻¹ := (hη a).trans (WeilDeligneTheory.F.hecke_spec c a g hg)
    refine (iff_of_eq (congrArg (· = 1) e)).trans (inv_eq_one.trans ((hχ g).trans ?_))
    refine ((gr k).2.2 k' ⟨le, inferInstance, fun a ha b hb => ?_⟩).1 a g hg
    have cm (x y : Gal k) : ((x * y * x⁻¹ * y⁻¹ : Gal k) : G) ∈ Gal k' := (hξ _).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel])
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using cm ⟨a, ha⟩ ⟨b, hb⟩
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (gr : GlobRec)
include W P F B gr
end AutomorphicRepresentationsGL
