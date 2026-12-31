import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Filtration
import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

open scoped commutatorElement
open Pointwise Classical

namespace PadicSections
namespace G

variable {l : ℕ}

def BoundedSupports (Q : Type) (k : ℕ) : Type := {y : Finset Q // y.card ≤ k + 1}

instance boundedSupportsMulAction {G Q : Type} [Group G] [MulAction G Q] (k : ℕ) :
    MulAction G (BoundedSupports Q k) where
  smul g y := ⟨g • y.1, by rw [Finset.card_smul_finset]; exact y.2⟩
  one_smul y := Subtype.ext (one_smul G y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

def generatorConjugate (D : SdDatum l) (w : D.E) : D.E := w * D.de * w⁻¹

theorem generatorConjugate_mem (D : SdDatum l) (w : D.E) : generatorConjugate D w ∈ LfJ D.de := by
  have h1 : D.de ∈ Subgroup.normalClosure ({D.de} : Set D.E) :=
    Subgroup.subset_normalClosure (Set.mem_singleton _)
  have h2 := (Subgroup.normalClosure_normal (s := ({D.de} : Set D.E))).conj_mem _ h1 w
  exact Subgroup.le_topologicalClosure _ h2

end G
end PadicSections

end
