import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F

noncomputable section

open Filter Topology

abbrev Hy : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev SeqOf (α : Type) : Type := ℕ → Finset α

abbrev Seq (N ℓ : ℕ) : Type := SeqOf (X N ℓ)

def ee (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def EventuallyForAllInSeq {α : Type} (S : SeqOf α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in Hy, ∀ x ∈ S m, P m x

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : Seq N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ EventuallyForAllInSeq S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure Par (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  c_ne : ∀ m j, c m j ≠ 0
  lam_tendsto : Tendsto lam Hy (𝓝 0)

def Par.nu {ℓ : ℕ} (π : Par ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * ee (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev Par.W {ℓ : ℕ} (π : Par ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def Par.arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.nu m x.2, x.1)

def Adm {N ℓ : ℕ} (T : ℕ → ℝ) (π : Par ℓ) (S : Seq N ℓ) : Prop :=
  ∀ C : ℝ, EventuallyForAllInSeq S (fun m x => ‖π.nu m x.2‖ ≤ T m ^ (-C))

def RepresentedByAnalyticGerm {N ℓ : ℕ} (π : Par ℓ) (S : Seq N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    EventuallyForAllInSeq S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def InF {N ℓ : ℕ} (T : ℕ → ℝ) (S : Seq N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : Par ℓ) (Φ : π.W N → ℂ), Adm T π S ∧ RepresentedByAnalyticGerm π S Φ f

def zeroInitialCoords {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def ej (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def Dep {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (zeroInitialCoords j (A w.2.2)))

def IsTower {N ℓ : ℕ} (T : ℕ → ℝ) (S : Seq N ℓ) (s : ℕ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ Adm T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ Dep A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (ej N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      EventuallyForAllInSeq S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (ej N j)) ≠ 0)

def Tower {N ℓ : ℕ} (T : ℕ → ℝ) (S : Seq N ℓ) (s : ℕ) : Prop :=
  ∃ (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), IsTower T S s π A P

end

end ZilberPinkModular.F
