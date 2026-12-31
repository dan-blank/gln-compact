import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.OpenSubgroupDefs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement

namespace AbsoluteGrothendieck.PuncturedLineInertia
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section

def TsenBaseNontrivialSolution : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (ι σ : Type) [Fintype ι] [Fintype σ]
    (f : ι → MvPolynomial σ k), Fintype.card ι < Fintype.card σ → (∀ i : ι, MvPolynomial.constantCoeff (f i) = 0) →
    ∃ x : σ → k, x ≠ 0 ∧ ∀ i : ι, MvPolynomial.eval x (f i) = 0
def TsenTheorem : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] (ι σ : Type) [Fintype ι] [Fintype σ] (e : ℕ)
    (f : ι → MvPolynomial σ M), 0 < e → e * Fintype.card ι < Fintype.card σ → (∀ i : ι, (f i).IsHomogeneous e) →
    ∃ x : σ → M, x ≠ 0 ∧ ∀ i : ι, MvPolynomial.eval x (f i) = 0
def NormStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] (E : Type) [Field E] [Algebra M E] [FiniteDimensional M E],
    Function.Surjective (Algebra.norm M : E → M)

variable (p : ℕ) [Fact p.Prime]

def H2ConditionOpenSubgroup : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] (E : Type) [Field E] [Algebra M E] [FiniteDimensional M E] [IsGalois M E],
    IsPGroup p (E ≃ₐ[M] E) → ∀ c : (E ≃ₐ[M] E) → (E ≃ₐ[M] E) → E, (∀ σ τ : E ≃ₐ[M] E, c σ τ ≠ 0) →
    (∀ σ τ υ : E ≃ₐ[M] E, c σ τ * c (σ * τ) υ = σ (c τ υ) * c σ (τ * υ)) →
    ∃ b : (E ≃ₐ[M] E) → E, (∀ σ : E ≃ₐ[M] E, b σ ≠ 0) ∧ ∀ σ τ : E ≃ₐ[M] E, c σ τ * b (σ * τ) = b σ * σ (b τ)
def Cen {P Q : Type} [Group P] [Group Q] (q : P →* Q) : Prop :=
  Finite P ∧ IsPGroup p P ∧ Function.Surjective q ∧ q.ker ≤ Subgroup.center P ∧ Nat.card q.ker = p
def Proj (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∀ (P Q : Type) [Group P] [Group Q] (q : P →* Q), Cen p q → ∀ t : F →* Q, IsLocallyConstant t →
    ∃ s : F →* P, IsLocallyConstant s ∧ ∀ y : F, q (s y) = t y
def LiftingStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M], Proj p (AbsoluteGrothendieck.ClassGroupPTorsion.GaM M)

def Gens {F ι : Type} [Group F] [TopologicalSpace F] (x : ι → F) : Prop :=
  ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ i : ι, χ (x i) = 1) → χ = 1
def FreenessStatement : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (m : ℕ) (x : Fin m → F),
    Proj p F → Gens p x → (∀ i : Fin m, ∃ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ ∧
      ∀ j : Fin m, χ (x j) = Multiplicative.ofAdd (if j = i then 1 else 0)) →
    FreeSys p (⊤ : Subgroup F) m fun i : Fin m => ⟨x i, Subgroup.mem_top _⟩
section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
def Act1 (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) : Prop :=
  IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧ Continuous (fun q : G1 × F => ρ1 q.1 q.2) ∧
  (∀ τ : padicInertiaSubgroup p, τ ∈ H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1) ∧
  ∀ (τ : H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = ρ τ
end

def LangStatement : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F),
    Act1 p ρ1 ρ → (∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤) →
    openSubgroupHomologyHodgeTate p H0 F ρ → HasHodgeTateHomology ρ1
end
end AbsoluteGrothendieck.PuncturedLineInertia
