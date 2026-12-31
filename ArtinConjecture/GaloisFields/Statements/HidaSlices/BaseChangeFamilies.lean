import ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheoremFamilies
import ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice Seed IsLimField CanP Lies PadicComplexUltrapower)
open DworkFamily.St (Fld Gal AbsGaloisRat cyc)
open ArtinGalois.ZW (Fits Reached RootsPow IsOf IsBase IsBaseChangeFamily)
open scoped Classical
noncomputable section
namespace ArtinGalois.ZX

def AllSl (P : ∀ [CanP] (J : ArtinGalois.Fam.Base) (D : Datum J) (c : Coef J) (A : F0 D) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c), Slice a b → ArtinSoluble.Z.Base J.p → Prop) : Prop :=
  ∀ [CanP] J D c A 𝔊 φ0 𝓕 a b Sl Bz, Seed A c φ0 → cyc J.p ≤ D.K → (∃ Ω, A.IsDisjointTotallyRealField Ω) → D.N = J.p → Fits Bz →
    P J D c A 𝔊 φ0 𝓕 a b Sl Bz

section inst
variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}
def InvolK (D : Datum J) (g : 𝔾 J.p) : Prop :=
  toAbsoluteGalois J.p g ∈ Gal D.F ∧ toAbsoluteGalois J.p g ∉ Gal J.E ∧ (J.p : ℤ_[J.p]) ∣ eps J.p g + 1 ∧ g * g ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D ∧
    ∀ h ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D, g * h * g⁻¹ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D
def Invol (R : Reached D A) (g : 𝔾 J.p) : Prop := InvolK D g ∧ (∀ h ∈ R.L, g * h * g⁻¹ ∈ R.L) ∧ g * g ∈ R.L

structure PolarisedSliceFamilyTower (Bz : ArtinSoluble.Z.Base J.p) (Sl : Slice a b) where
  X0 : Family Bz (LimitField.ofField J.p D.K) Sl.Λ
  base : IsBase Sl X0
  fam : ∀ R : Reached D A, Family Bz R.L Sl.Λ
  isBaseChangeFamily_fam : ∀ R, IsBaseChangeFamily X0 R (fam R)
  polarised0 : ∀ g, InvolK D g → X0.Polarised g
  polarised : ∀ R g, Invol R g → (fam R).Polarised g

end inst
section nodes
def UnramifiedEulerBaseChangeSatake : Prop := ArtinGalois.Fam.BaseChangeTowerProperties → ArtinGalois.ZZ.LocWell → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (π π' : Form)
  [IsTotallyComplex π.K] (v : QPlace), ArtinGalois.Fam.Reach π.K π'.K → π.x = 0 → π'.x = 0 → ¬ ((p : AlgebraicIntegers₃) ∈ v.ideal) →
  π.IsBC π' → π.Unr v → π'.Unr v ∧ RootsPow (resDeg π'.G v / resDeg π.G v) (π.H ι v) (π'.H ι v)

def FamiliesAreSliced : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl Bz => ∀ T : PolarisedSliceFamilyTower Bz Sl, ArtinGalois.ZZ.Sliced T.X0 ∧ ∀ R, ArtinGalois.ZZ.Sliced (T.fam R)
def FiniteOrderCountableAll : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderCountableAll
def ReachK : Prop := ∀ [CanP], ArtinGalois.ZW.ReachK
end nodes
end ArtinGalois.ZX
