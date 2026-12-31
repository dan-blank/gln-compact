import AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.TameCharacters
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.ZetaPurityStatements
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace G

open Classical B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_eq_sum_of_isAlgClosed [IsAlgClosed k] (hF : B.IsFunField k F) (D : HDiv k F) :
    D.deg = D.sum fun _ m => m := by
  unfold HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V]; simp

theorem picHyp_of_isFunField (p : ℕ) (hp : p.Prime) [CharP k p] [IsAlgClosed k]
    (hF : B.IsFunField k F) : PicHyp k F := by
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (p + 1)
  exact (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny k F p l g inferInstance hp inferInstance hl
    (by omega) hF hg).1

end G
end PadicSections
