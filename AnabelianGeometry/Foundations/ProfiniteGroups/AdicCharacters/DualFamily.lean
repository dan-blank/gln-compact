import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Abelianization
import AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.CompatibleLimit
import AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.SeparatingCharacters

noncomputable section

namespace PadicSections
namespace G
namespace DualCharactersPadicLimit

open AdicLimitOfResidues

variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compat (x : ι → G) (D : (c : ℕ) → ι → (G →* Multiplicative (ZMod (l ^ (c + 1)))))
    (hDc : ∀ c i, Continuous (D c i))
    (hDx : ∀ c i m, D c i (x m) = Multiplicative.ofAdd (if i = m then 1 else 0))
    (huniq : ∀ c, ∀ χ χ' : G →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ → Continuous χ' →
      (∀ m, χ (x m) = χ' (x m)) → χ = χ') (i : ι) :
    PadicLimitCharacter.Compat (fun c => D c i) := by
  intro c σ
  let castM : Multiplicative (ZMod (l ^ (c + 1 + 1))) →* Multiplicative (ZMod (l ^ (c + 1))) :=
    AddMonoidHom.toMultiplicative
      (ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1)))).toAddMonoidHom
  have h := huniq c (castM.comp (D (c + 1) i)) (D c i)
    ((continuous_of_discreteTopology (f := castM)).comp (hDc (c + 1) i)) (hDc c i) (by
      intro m
      rw [MonoidHom.comp_apply, hDx (c + 1) i m, hDx c i m]
      split_ifs
      · exact congrArg Multiplicative.ofAdd
          (map_one (ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1)))))
      · exact congrArg Multiplicative.ofAdd
          (map_zero (ZMod.castHom (pow_dvd_pow l (Nat.le_succ (c + 1))) (ZMod (l ^ (c + 1))))))
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h σ)

end DualCharactersPadicLimit
end G
end PadicSections
