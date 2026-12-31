import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenKernels
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR ChainFixerTower

namespace InertiaCommutatorIntersection

variable {k : Type} [Field k] [IsAlgClosed k]

theorem eq_one {l n : ℕ} [Fact l.Prime] (hl0 : (l : k) ≠ 0) (a : Fin n → Option k)
    (z : ℕ → k) (hz : twRoots k l z) (r : ℕ → MarkedLineTower l a) (hr0 : ∀ m, r m ≠ 0)
    (ch : MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ (σ : MarkedLineGaloisGroup l a) m, σ (r m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch σ))).val) * r m)
    (si : MarkedLineGaloisGroup l a) (hu : IsUnit (Multiplicative.toAdd (ch si))) (x : MarkedLineGaloisGroup l a)
    (hx : x ∈ (Subgroup.zpowers si).topologicalClosure)
    (hxc : x ∈ (commutator (MarkedLineGaloisGroup l a)).topologicalClosure) : x = 1 := by
  have hker : ∀ m, IsOpen ((ProcyclicPadicCharacters.characterModPow ch m).ker : Set (MarkedLineGaloisGroup l a)) :=
    isOpen_ker_kummerCharacter_modPow a z hz r hr0 ch hrel
  refine ProcyclicPadicCharacters.inj ch hker hu (fun g hg => exists_open_subgroup_notMem_pow_mem (Fact.out) hl0 a si g hg) hx ?_
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  have hcl : (commutator (MarkedLineGaloisGroup l a)).topologicalClosure ≤ (ProcyclicPadicCharacters.characterModPow ch m).ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
      (Subgroup.isClosed_of_isOpen _ (hker m))
  have h1 := hcl hxc
  rw [MonoidHom.mem_ker] at h1
  rw [map_zero, ← ProcyclicPadicCharacters.characterModPow_apply, h1]
  rfl

end InertiaCommutatorIntersection

end G
end PadicSections
