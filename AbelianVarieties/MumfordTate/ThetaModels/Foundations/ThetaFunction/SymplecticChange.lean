import Mathlib.Algebra.Module.StablyFree.Basic
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.FourierCube
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.QuasiPeriod

section

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def IsSignSection (Ω : Matrix n n ℂ) (L : AddSubgroup (RatVector n)) (F : RealVector n → ℂ) :
    Prop :=
  IsHolomorphicSection Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    levelTranslate 1 (toRealVector b) F = ε • F

structure IsAlgebraicTheta {M : AlgNumberField} (E : ℚ → AlgNumbers) (θ : RatVector n →
    AlgNumbers) (Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)) :
    Prop where
  tht : ∀ r, 2 ≤ r → IsThetaValues r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, ActsOnValues E θ g.1 N U ∧ ∀ a : RatVector n,
    N • a ∈ integralLattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ g : AbsGalois M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  unr : ∃ m, ∀ g : AbsGalois M, IsInertiaAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  cx : ∀ e : AlgNumbers →+* ℂ, ∃ Ω F, IsPeriodMatrix Ω ∧ IsSignSection Ω (integralLattice n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : RatVector n →ₗ[ℚ] RatVector n,
    (∀ l ∈ integralLattice n, U l ∈ integralLattice n) ∧ ∀ a, N • a ∈ integralLattice n →
      e (θ a) = F (toRealVector (U a)) ∧
      ∀ b, N • b ∈ integralLattice n →
        e (E (ratSymplectic a b)) = expPiI (ratSymplectic (U a) (U b))

structure IsComplexModel (e : AlgNumbers →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    AlgNumbers) (θ : RatVector n → AlgNumbers) : Prop where
  sg : IsPeriodMatrix Ω
  ex : ∀ t, e (E t) = expPiI t
  th : ∀ a, realTheta Ω (toRealVector a) = c * e (θ a)

end Abc.ThetaFunction

end

end

section

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgNumberField} [NumberField M] {E : ℚ →
    AlgNumbers} {θ : RatVector n → AlgNumbers}
  {Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatVector n)} {R : Finset (RatVector n)} {F : RealVector n → ℂ}

omit [Fintype n] [DecidableEq n] in
theorem realVector_add_of_rat (a b : RatVector n) :
    toRealVector (a + b) = toRealVector a + toRealVector b := by ext <;> simp [toRealVector]

omit [DecidableEq n] in
theorem symplectic_realVector (a b : RatVector n) :
    realSymplectic (toRealVector a) (toRealVector b) = ratSymplectic a b := by
      simp [realSymplectic, ratSymplectic, toRealVector, dotProduct]

end Abc.ThetaFunction

end

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : AlgNumberField} [NumberField M]
  {E : ℚ → AlgNumbers} {θ : RatVector n → AlgNumbers} {Φ : AbsGalois M →* AddMonoid.End
    (RatVector n ⧸ integralLattice n)} {θ' : RatVector n' → AlgNumbers}
  {Φ' : AbsGalois M →* AddMonoid.End (RatVector n' ⧸ integralLattice n')} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def rationalComponent (l : ℝ →ₗ[ℚ] ℚ) : RealVector n →ₗ[ℚ] RatVector n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def rationalInclusion : RatVector n →ₗ[ℚ] RealVector n :=
  (AddMonoidHom.mk' toRealVector realVector_add_of_rat).toRatLinearMap

omit [Fintype n] in
theorem rationalPart_smul_real (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : RatVector n) :
    rationalComponent l (t • toRealVector a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [rationalComponent, toRealVector, this]

theorem exists_basis_real_rational :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (RealVector n)) (b' : Module.Basis (n ⊕ n) ℚ (RatVector n)),
    (∀ i, toRealVector (b' i) = b i) ∧ ∀ a ∈ integralLattice n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [toRealVector, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := mem_integralLattice_iff_exists_intCast.1 ha
    rcases i with i | i <;> simp

theorem real_vector_induction {p : RealVector n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • toRealVector a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_basis_real_rational (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem exists_real_extension_rationalPart (φ : RatVector n →ₗ[ℚ] RatVector n') :
    ∃ φ' : RealVector n →ₗ[ℝ] RealVector n', (∀ a, φ' (toRealVector a) = toRealVector (φ a)) ∧
    ∀ l x, rationalComponent l (φ' x) = φ (rationalComponent l x) := by
  obtain ⟨b, b', e, -⟩ := exists_basis_real_rational (n := n)
  have k : ∀ a, b.constr ℝ (fun i => toRealVector (φ (b' i))) (toRealVector a) = toRealVector
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => toRealVector (φ (b' i))).restrictScalars ℚ).comp rationalInclusion)
    (f₂ := rationalInclusion.comp φ) fun i => by
      change b.constr ℝ _ (toRealVector (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => real_vector_induction (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, rationalPart_smul_real, rationalPart_smul_real, map_smul]

end

variable {P : RealVector n ≃ₗ[ℝ] (n → ℂ)} {J : RealVector n →ₗ[ℝ] RealVector n} {j : (ℝ →ₗ[ℚ] ℚ) →
    RatVector n →ₗ[ℚ] RatVector n}
  {P' : RealVector n' ≃ₗ[ℝ] (n' → ℂ)} {J' : RealVector n' →ₗ[ℝ] RealVector n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    RatVector n' →ₗ[ℚ] RatVector n'}

end Abc.ThetaFunction

end

end
