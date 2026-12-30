import AnabelianGeometry.TameKummerData.TwoUnits
import AnabelianGeometry.TameKummerData.FieldWithUnitGroup
import AnabelianGeometry.TameKummerData.DworkLemma
import AnabelianGeometry.TameKummerData.MetabelianMagnusModel
import AnabelianGeometry.TameKummerData.FreeProPTower

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

def twoFiniteCusps : S6Cusps where
  ι := Fin 2
  ord := [0, 1]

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

def commutativeImage (f : NoncommPadicPowerSeries p (Fin 2)) : MvPowerSeries (Fin 2) ℤ_[p] :=
  fun k => ∑ v ∈ (Finset.univ : Finset (Fin (k 0 + k 1) → Fin 2)).filter
      (fun v => (Finset.univ.filter fun i => v i = 0).card = k 0), f (List.ofFn v)

def isMagnusMetabelianImage (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])) (g : NoncommPadicPowerSeries p (Fin 2)) (m : D.Pr) : Prop :=
  ((m.1 : (MvPowerSeries (Fin 2) ℤ_[p])ˣ) : MvPowerSeries (Fin 2) ℤ_[p]) = commutativeImage g ∧
    ∀ i : Fin 2, m.2 i = commutativeImage (fun w => g (w ++ [i]))

def aMuIs (D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])) (ρJ ρ0J : G → twoFiniteCusps.End' p) (si : G)
    (r : MvPowerSeries (Fin 2) ℤ_[p]) : Prop :=
  ∃ b : twoFiniteCusps.ι → NoncommPadicPowerSeries p twoFiniteCusps.ι, (∀ c, b c ∈ gam p twoFiniteCusps.ι 2) ∧
    (∀ g ∈ F p twoFiniteCusps.ι, ρJ si g = twoFiniteCusps.aut b (ρ0J si g)) ∧
    ∃ m0 m1 : D.Pr, isMagnusMetabelianImage D (b (0 : Fin 2)) m0 ∧ isMagnusMetabelianImage D (b (1 : Fin 2)) m1 ∧ r = D.mu (m0, m1)

def aGrp (chi : G →* ℤ_[p]ˣ) (I : Subgroup G) : Prop :=
  (∃ γ : G, ‖((chi γ : ℤ_[p]) : ℚ_[p]) - 1‖ < 1 ∧ ∀ n : ℕ, 0 < n → (chi γ) ^ n ≠ 1) ∧
  (∀ s t : G, s * t * s⁻¹ * t⁻¹ ∈ I) ∧
  (∃ n : ℕ, 0 < n ∧ ∀ s : G, ∃ t ∈ I, chi t = chi s ^ n)

end

end TameKummerData
