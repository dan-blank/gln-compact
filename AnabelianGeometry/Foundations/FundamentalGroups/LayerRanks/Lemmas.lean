import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.RelativeDegree
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace LayerRankPreliminaries

open B LabelledGroupData UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem towHyp (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (i : ℕ) :
    twTowHyp (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
  obtain ⟨hstd, -, -, hci, hl, hlk, hA, hS, -⟩ := hyp
  obtain ⟨-, hSg⟩ := (hS i).2.1
  have hfin : (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  refine ⟨(hstd i).1, hci i, (hstd i).2.1, (hA i).1, (hA i).2, hl, hlk i, hfin, fun g' hg' => ?_⟩
  have h1 := hSg g' hg'
  have h2 : (Set.range fun c => S c i).ncard ≤ (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).ncard :=
    Set.ncard_le_ncard Set.subset_union_left hfin
  have : ((Set.range fun c => S c i).ncard : ℤ) ≤ ((FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).ncard : ℤ) := by
    exact_mod_cast h2
  linarith

end LayerRankPreliminaries
end G
end PadicSections
