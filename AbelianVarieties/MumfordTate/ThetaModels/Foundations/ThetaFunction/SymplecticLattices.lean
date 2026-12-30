import Mathlib.Data.Rat.Star
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Height.SmallGenerator
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.FrobeniusBasis
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SectionSpace
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SymplecticChange

section

section
open Abc.ComplexTorus Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgNumberField} [NumberField M] {E : ℚ →
    AlgNumbers} {θ : RatVector n → AlgNumbers}
  {Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatVector n)} {R : Finset (RatVector n)} {F : RealVector n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure IsHyperbolicFamily (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  uu : ∀ i j, β (u i) (u j) = 0
  vv : ∀ i j, β (v i) (v j) = 0
  uv : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem IsHyperbolicFamily.linearIndependent (_alt : ∀ x y,
    β x y = -β y x) (G : IsHyperbolicFamily β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.vv, G.uv] using congrArg (fun x => β x (v i)) ha
  · simpa [G.uu, G.uv] using congrArg (β (u i)) ha

end

noncomputable def standardBasis (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (RatVector n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def symplecticBilin (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (RatVector n) :=
  LinearMap.mk₂ ℚ ratSymplectic (fun _ _ _ => by simp [ratSymplectic]; ring) (fun _ _ _ => by
    simp [ratSymplectic]; ring)
    (fun _ _ _ => by simp [ratSymplectic]; ring) fun _ _ _ => by simp [ratSymplectic]; ring

omit [DecidableEq n] in
theorem ratStandardBasis_repr (a : RatVector n) :
    ∀ i, (standardBasis n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [standardBasis]

omit [DecidableEq n] in
theorem mem_integralLattice_iff_repr {a : RatVector n} :
    a ∈ integralLattice n ↔ ∀ i, ∃ z : ℤ, (standardBasis n).repr a i = z := by
  simp [integralLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    ratStandardBasis_repr,
    eq_comm]

omit [DecidableEq n] in
theorem exists_int_symplectic_of_mem_integralLattice {a b : RatVector n}
    (ha : a ∈ integralLattice n) (hb : b ∈ integralLattice n) : ∃ z : ℤ, ratSymplectic a b = z := by
  choose x hx using mem_integralLattice_iff_repr.1 ha
  choose y hy using mem_integralLattice_iff_repr.1 hb
  simp only [ratStandardBasis_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [ratSymplectic, dotProduct, ← hx, ← hy]

end Abc.ThetaFunction

end

end

section

section
open Abc.Galois Abc.HeightBound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace Abc.ThetaFunction

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgNumberField} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ →
    AlgebraicNumbers}

structure ThetaModel (M : AlgNumberField) (e : AlgebraicNumbers →+* ℂ) (ε : ℚ →
    AlgebraicNumbers) (n : Type) [Fintype n] [DecidableEq n] where
  θ : RatVector n → AlgebraicNumbers
  Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)
  Ω : Matrix n n ℂ
  c : ℂ
  av : IsAlgebraicTheta ε θ Φ
  md : IsComplexModel e Ω c ε θ

structure IsStableSelfDual (Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n))
    (l : ℕ) (L : AddSubgroup (RatVector n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, ratSymplectic a b = z
  le : ∀ a ∈ L, l • a ∈ integralLattice n
  stab : ∀ g (a a' : RatVector n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end Abc.ThetaFunction

end

end

section
open Abc.Galois Abc.HeightBound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace Abc.ThetaFunction

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgNumberField} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ →
    AlgebraicNumbers}

theorem IsStableSelfDual.nsmul_mem {Φ : AbsGalois M →* AddMonoid.End
    (RatVector n ⧸ integralLattice n)} {l : ℕ} {L : AddSubgroup (RatVector n)}
    (h : IsStableSelfDual Φ l L) {a : RatVector n} (ha : a ∈ integralLattice n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := exists_int_symplectic_of_mem_integralLattice ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change symplecticBilin n _ _ = symplecticBilin n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

end Abc.ThetaFunction

end

end

end
