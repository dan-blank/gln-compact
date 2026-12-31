import ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
import Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter
namespace ArtinGalois.SmallHeckeOperators
open ArtinGalois.UGrp ArtinGalois.UGrpF

section hecke
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable (K) in
abbrev Pt : Type := RamanujanSelberg.Pl K → Multiset ℂ

variable (K N) in
structure SphericalHeckeElement where
  S : Finset (RamanujanSelberg.Pl K)
  f : (∀ w : S, GL (Fin N) (w.1.adicCompletion K)) → ℂ
  bi : ∀ k k' g, (∀ w, k w ∈ RamanujanSelberg.KO w.1 N) → (∀ w, k' w ∈ RamanujanSelberg.KO w.1 N) → f (k * g * k') = f g
  fin : ∃ F : Finset (∀ w : S, GL (Fin N) (w.1.adicCompletion K)), ∀ g, f g ≠ 0 →
    ∃ y ∈ F, ∃ k, (∀ w, k w ∈ RamanujanSelberg.KO w.1 N) ∧ g = y * k

namespace SphericalHeckeElement
variable (h : SphericalHeckeElement K N)
def MaximalCompactAtPlaces : Subgroup (∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) := Subgroup.pi Set.univ fun w => RamanujanSelberg.KO w.1 N
def UnitriangularAtPlaces : Subgroup (∀ w : h.S, GL (Fin N) (w.1.adicCompletion K)) := Subgroup.pi Set.univ fun _ =>
  Subgroup.closure {g | ∀ a b, b ≤ a → g.val a b = (1 : Matrix (Fin N) (Fin N) _) a b}
def ϖ (w : RamanujanSelberg.Pl K) : (w.adicCompletion K)ˣ := Classical.epsilon (RamanujanSelberg.Unif w)
def dμ (μ : h.S → Fin N → ℤ) : ∀ w : h.S, GL (Fin N) (w.1.adicCompletion K) := fun w => SymplecticTransfer.dg fun i => ϖ w.1 ^ μ w i
def δh (μ : h.S → Fin N → ℤ) : ℝ := ∏ w, RamanujanSelberg.q w.1 ^ (-(∑ i : Fin N, ∑ j : Fin N, if i < j then ((μ w i : ℝ) - μ w j) else 0) / 2)
def ev (x : Pt K) : ℂ := ∑ᶠ μ : h.S → Fin N → ℤ, (h.δh μ : ℂ) *
  (∑ᶠ u : h.UnitriangularAtPlaces ⧸ (h.UnitriangularAtPlaces ⊓ h.MaximalCompactAtPlaces).subgroupOf h.UnitriangularAtPlaces, h.f (h.dμ μ * (u.out : ∀ w : h.S, _))) *
  ∏ w, ∏ i : Fin N, ((x w.1).toList.getD (i : ℕ) 1) ^ μ w i
end SphericalHeckeElement

abbrev MvLaurentPolynomial₂ (d : ℕ) : Type := (Fin d → ℤ) →₀ ℂ
def MvLaurentPolynomial₂.ev {d : ℕ} (p : MvLaurentPolynomial₂ d) (z : Fin d → ℂ) : ℂ := p.sum fun e c => c * ∏ i, z i ^ e i
end hecke

end ArtinGalois.SmallHeckeOperators
