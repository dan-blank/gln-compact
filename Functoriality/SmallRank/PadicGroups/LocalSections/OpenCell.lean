import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
namespace LA
theorem exists_principalCongruence_level_fixing {X : Type} {ξ : GL (Fin n) (Fv F v) → X} (h : FSmooth ξ) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∀ a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt a ξ = ξ := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (IsOpen.mem_nhds h (rightTranslate_one₃ ξ))
  exact ⟨max m m₀, le_max_right _ _, fun a ha => hm a (principalCongruenceSubgroupGL_anti (le_max_left _ _) ha)⟩
end LA
end SymplecticTransfer
