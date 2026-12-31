import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ShtukaStages
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers
import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Main

noncomputable section
namespace FormsAsCovers.Tests.Global.StructureSheafExamples
open GaussianFoundations.Laurent (Op)
open scoped Grand.Volume
open GaussianFoundations Grand Grand.Limit NumberField Filter FormsAsCovers.Graph

inductive IsComplexes {Q : Type} (d : ℕ) : ∀ T : Tests.Sheaves Q, (T.Ob → ℝ) → Prop
  | mk {A : Type} [Ring A] {Y : Tests.Space Q} (F : Tests.Filtration Y (d + 1) A) (H) (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] :
    IsComplexes d (F.sheaves H R) fun M => (Cox.IsomorphismClass.out M).obj.chi 0

theorem IsComplexes.isTest {Q : Type} {d} {T : Tests.Sheaves Q} {χ} (h : IsComplexes d T χ) (S) : T.IsTest S 1 χ := by
  cases h; exact Cox.isTest_chi _ _ _

theorem IsComplexes.const {Q : Type} {d} {T : Tests.Sheaves Q} {χ} (h : IsComplexes d T χ) : T.C = Cox.const (d + 1) 0 := by
  cases h; rfl

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {P : Type} [PairPlaces n P] {J : Joined L n} (h : Realises P J.numbers (tropical n)) (two : 2 ≤ frank n)

include h two

end FormsAsCovers.Tests.Global.StructureSheafExamples
