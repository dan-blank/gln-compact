import AnabelianGeometry.TameKummerData.TwoUnits
import AnabelianGeometry.TameKummerData.FieldWithUnitGroup
import AnabelianGeometry.TameKummerData.MetabelianMagnusModel
import AnabelianGeometry.TameKummerData.FreeProPTower

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

def aCocyc (chi : G →* ℤ_[p]ˣ) (H : Subgroup G) (f : G → ℤ_[p]) : Prop :=
  ∀ s ∈ H, ∀ t ∈ H, f (s * t) = f s + (chi s : ℤ_[p]) * f t

structure finiteIndexCocycle (chi : G →* ℤ_[p]ˣ) where
  H : Subgroup G
  fin : H.FiniteIndex
  f : G → ℤ_[p]
  isCocycle₅ : aCocyc chi H f

def aRel (chi : G →* ℤ_[p]ˣ) (x y : finiteIndexCocycle chi) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ H ≤ x.H ∧ H ≤ y.H ∧
    ∃ t : ℤ_[p], ∀ s ∈ H, x.f s - y.f s = ((chi s : ℤ_[p]) - 1) * t

structure cohomologyColimitData (chi : G →* ℤ_[p]ˣ) where
  KK : Type
  [grp : CommGroup KK]
  cls : finiteIndexCocycle chi → KK
  cls_eq : ∀ x y, cls x = cls y ↔ aRel chi x y
  cls_mul : ∀ x y z : finiteIndexCocycle chi, z.H ≤ x.H → z.H ≤ y.H →
    (∀ s ∈ z.H, z.f s = x.f s + y.f s) → cls z = cls x * cls y

attribute [instance] cohomologyColimitData.grp

structure aLocal (p : ℕ) [Fact p.Prime] {Ω W0 : Type} [Field Ω] [Field W0] [Algebra W0 Ω]
    (KK : Type) [CommGroup KK] (Fd : MField p Ω W0 KK) where
  M : Type
  [nf : NormedField M]
  [cs : CompleteSpace M]
  [um : IsUltrametricDist M]
  B : S2Base p M
  L : ℕ → Type
  [levelNormedField : ∀ m, NormedField (L m)]
  [lna : ∀ m, NormedAlgebra M (L m)]
  [levelIsUltrametricDist : ∀ m, IsUltrametricDist (L m)]
  T : S2Tower p M B L
  M0 : Subfield M
  pi_mem : B.pi ∈ M0
  teich_mem : ∀ z ∈ B.teich, z ∈ M0
  io : M0 →+* Ω
  ka : S2Class p M → KK
  rep : ∀ (a : S2Class p M) (x : M0), RepresentsClassModTeichmuller B a (x : M) →
    ∀ h : io x ≠ 0, Fd.br (Units.mk0 (io x) h) = ka a

attribute [instance] aLocal.nf aLocal.cs aLocal.um aLocal.levelNormedField aLocal.lna aLocal.levelIsUltrametricDist

end

end TameKummerData
