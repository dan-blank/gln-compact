import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev cyclotomicCharPow (σ : padicInertiaSubgroup p) (k : ℤ) : ℂ_[p] :=
  (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ k : ℤ_[p]ˣ) : ℤ_[p])

def IsFreeProPBasis {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (d : ℕ)
    (g : Fin d → V) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a : Fin d → P,
    ∃! f : V →* P, IsLocallyConstant f ∧ ∀ i, f (g i) = a i

def IsPPowerOrderChar {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F)
    (ψ : V →* ℂ_[p]ˣ) : Prop :=
  IsLocallyConstant ψ ∧ ∃ n : ℕ, ∀ v, ψ v ^ (p ^ n) = 1

def PPowerTorsionChars {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (n : ℕ) : Type :=
  {ψ : V →* ℂ_[p]ˣ // IsLocallyConstant ψ ∧ ∀ v, ψ v ^ (p ^ n) = 1}

def crossedHomSubmodule {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) :
    Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {φ | Continuous φ ∧ ∀ v w, φ (v * w) = φ v + (ψ v : ℂ_[p]) * φ w}
  add_mem' := by
    rintro φ φ' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨h1.add h1', fun v w => ?_⟩
    simp only [Pi.add_apply, h2, h2']
    ring
  zero_mem' := ⟨continuous_const, fun v w => by simp⟩
  smul_mem' := by
    rintro c φ ⟨h1, h2⟩
    refine ⟨continuous_const.mul h1, fun v w => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, h2]
    ring

def coboundarySubmodule {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) :
    Submodule ℂ_[p] (V → ℂ_[p]) :=
  Submodule.span ℂ_[p] {fun v => (ψ v : ℂ_[p]) - 1}

def PreservesSubgroupChar {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (H : Subgroup (padicInertiaSubgroup p)) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) :
    Prop :=
  actionPreservesSubgroup p ρ H V ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
    (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p])

open Classical in
def twistedEquivarianceDefect {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F)
    (V : Subgroup F) (σ : H0) (k : ℤ) (φ : V → ℂ_[p]) : V → ℂ_[p] :=
  fun v => if h : ρ σ (v : F) ∈ V then
    φ ⟨ρ σ (v : F), h⟩ - cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • φ v) else 0

def HasCohomologyWeights {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (d : ℕ) (ks : Fin d → ℤ) :
    Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    PreservesSubgroupChar p ρ H V ψ ∧
    ∃ φ : Fin d → (V → ℂ_[p]), (∀ i, φ i ∈ crossedHomSubmodule p V ψ) ∧
      (∀ c : Fin d → ℂ_[p], (∑ i, c i • φ i) ∈ coboundarySubmodule p V ψ → c = 0) ∧
      (∀ f ∈ crossedHomSubmodule p V ψ, ∃ c : Fin d → ℂ_[p], f - ∑ i, c i • φ i ∈ coboundarySubmodule p V ψ) ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ i, twistedEquivarianceDefect p ρ V σ (ks i) (φ i) ∈ coboundarySubmodule p V ψ

def IsContinuousPadicAddHom {F : Type} [Group F] [TopologicalSpace F] (f : F → ℤ_[p]) : Prop :=
  Continuous f ∧ ∀ g h, f (g * h) = f g + f h

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
