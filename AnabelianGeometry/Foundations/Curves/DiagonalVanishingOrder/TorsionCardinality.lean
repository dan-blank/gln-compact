import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerFunctionNumerator
import AnabelianGeometry.Foundations.Curves.GeneralPoints.AvoidanceLemmas
import AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.InverseValue
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.CharacterSum
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionFinite

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

namespace TorsionRepresentativeCharSum

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}

def rep (T : ThetaVarietyData K Ω) (m : ℕ) (q : T.TorsionQuotient m) : T.M := ((Quotient.out q : T.TorsionPreimageSubgroup m) : T.M)

theorem rep_add (T : ThetaVarietyData K Ω) (m : ℕ) (q₁ q₂ : T.TorsionQuotient m) :
    rep T m (q₁ + q₂) - (rep T m q₁ + rep T m q₂) ∈ T.Λ := by
  have e : (QuotientAddGroup.mk (Quotient.out q₁ + Quotient.out q₂) : T.TorsionQuotient m) = q₁ + q₂ := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
  have e2 : (QuotientAddGroup.mk (Quotient.out (q₁ + q₂)) : T.TorsionQuotient m) = q₁ + q₂ := QuotientAddGroup.out_eq' _
  rw [← e] at e2
  have := QuotientAddGroup.eq.1 e2
  rw [AddSubgroup.mem_addSubgroupOf] at this
  have h3 : -(rep T m (q₁ + q₂)) + (rep T m q₁ + rep T m q₂) ∈ T.Λ := by simpa [rep] using this
  have := T.Λ.neg_mem h3
  rw [neg_add, neg_neg] at this
  rw [sub_eq_add_neg]; exact this

theorem exists_rep (T : ThetaVarietyData K Ω) (m : ℕ) (Z : T.M) (hZ : Z ∈ T.TorsionPreimageSubgroup m) : ∃ q : T.TorsionQuotient m, Z - rep T m q ∈ T.Λ := by
  refine ⟨QuotientAddGroup.mk ⟨Z, hZ⟩, ?_⟩
  have e2 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk ⟨Z, hZ⟩ : T.TorsionQuotient m)) : T.TorsionQuotient m) =
      QuotientAddGroup.mk ⟨Z, hZ⟩ := QuotientAddGroup.out_eq' _
  have := QuotientAddGroup.eq.1 e2
  rw [AddSubgroup.mem_addSubgroupOf] at this
  have h3 : -(rep T m (QuotientAddGroup.mk ⟨Z, hZ⟩)) + Z ∈ T.Λ := by simpa [rep] using this
  rwa [show Z - rep T m (QuotientAddGroup.mk ⟨Z, hZ⟩) = -(rep T m (QuotientAddGroup.mk ⟨Z, hZ⟩)) + Z by abel]

end TorsionRepresentativeCharSum

end PadicSections.G
