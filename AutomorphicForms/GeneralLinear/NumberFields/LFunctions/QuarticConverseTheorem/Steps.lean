import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.ShiftsDetermineCharacter
import GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Local (sm)
open Automorphic (IsChar)

def Gam (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun m => Gammaℝ (s + conj m) / Gammaℝ (1 - s + m)).prod
def Kills {Z : Type} [Group Z] (f : Z → ℂ) (H : Subgroup Z) : Prop := ∀ x ∈ H, f x = f 1
def smT {K : Type} [Field K] [NumberField K] (α : Sys K) : Terms := fun p j => sm α p j

structure Loc (Z : Type) [Group Z] [TopologicalSpace Z] (R : Sys ℚ → Prop) where
  ι : QuaternionForms.WeilReal →ₜ* Z
  Fr : Nat.Primes → Z
  In : Nat.Primes → Subgroup Z
  J : Nat.Primes → ℝ → Subgroup Z
  tm : (Z → ℂ) → Terms
  cd : (Z → ℂ) → Nat.Primes → ℝ
  anti (p) : Antitone (J p) ∧ ∀ s, J p s ≤ In p
  one : tm 1 = 1 ∧ cd 1 = 0
  add {m n f g} : IsChar m f → IsChar n g → tm (f + g) = tm f + tm g
  cj {m f} : IsChar m f → tm (star f) = star (tm f)
  ae {m f} : IsChar m f → ∀ᶠ p in cofinite, Kills f (In p)
  unr {m n f g p} : IsChar m f → IsChar n g → Kills f (In p) → (∀ j : ℕ+, tm (f * g) p j = f (Fr p ^ (j : ℕ)) * tm g p j) ∧ cd (f * g) p = m * cd g p
  unit {e p} : IsChar 1 e → ‖tm e p 1‖ = 1 → Kills e (In p)
  deep {n e g p s} : IsChar 1 e → IsChar n g → Kills g (J p s) → ¬Kills e (J p s) → tm (e * g) p = 0 ∧ cd (e * g) p = n * cd e p ∧ HasEntireContinuation (tm (e * g))
  slope {n g} {p : Nat.Primes} {s : ℝ} : IsChar n g → 1 < s → cd g p < (s - 1) * Real.log (p : ℕ) → Kills g (J p s)
  bound (p s) : ∃ B, ∀ e, IsChar 1 e → Kills e (J p s) → cd e p ≤ B
  equation {m f μ} : IsChar m f → FiniteCoverTheory.HasShifts (f ∘ ι) μ → ∃ c : ℂ, HasFunctionalEquation₂ (tm f) (tm (star f)) fun s => c * exp ((∑ᶠ p, cd f p : ℝ) * s) * Gam μ s
  dense {m n f g} : IsChar m f → IsChar n g → tm f =ᶠ[cofinite] tm g → f = g
  exact {m f r} {T : Finset (Pl ℚ)} {c : Fin r → Sys ℚ} : IsChar m f → (∀ i, IsUnimodularCuspidalOff T (c i)) → tm f =ᶠ[cofinite] smT (∑ i, c i) →
    ∀ p : Nat.Primes, (∀ v ∈ T, ((p : ℕ) : 𝓞 ℚ) ∉ v.asIdeal) → tm f p = smT (∑ i, c i) p
  dirichlet {m} (χ : DirichletCharacter ℂ m) : m ≠ 0 → ∃ e, IsChar 1 e ∧ tm e =ᶠ[cofinite] dirichletCharacterTerms χ
  pure {K : Type} [Field K] [NumberField K] {n} {α : Sys K} : SteinbergRankThree.Full.IsPure n α → ∃ m f, IsChar m f ∧ tm f =ᶠ[cofinite] smT α
  rep {γ} : R γ → Tm γ ∧ ∃ m f, IsChar m f ∧ tm f =ᶠ[cofinite] smT γ

end GeneralLinearForms.Converse
