import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypotheses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Matrix.Mul

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_isKummerData_of_compatibleRoots (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) :
    ∃ (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]), isKummerData S ε r κ := by
  obtain ⟨-, h2, h3, -⟩ := kummerDataExists_thm p CC S
  choose r hr using fun i => h2 (S.y i)
  choose κ hκ using fun i => h3 ε hε (S.y i) (gaussVariable_mem_FF S i) (gaussField_variable_ne_zero S i) (r i) (hr i)
  exact ⟨r, κ, hε, fun i => ⟨hr i, hκ i⟩⟩

theorem apply_zp_of_isRes (hR : RestrictionStatement) {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S)
    {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res) (σ : isometricAutFixing A.H) (a : ℤ_[p]) :
    σ.1 (S.zp a) = S.zp a := by
  rw [(hR p CC S A).2.1 a, hres σ]
  exact congrArg A.io (padicAbsGalois_smul_algebraMap (p := p) _ (a : ℚ_[p]))

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
