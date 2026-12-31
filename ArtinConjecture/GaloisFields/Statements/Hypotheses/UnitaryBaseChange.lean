import ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section sph
variable {k : Type} [Field k] [NumberField k] {N : ℕ} (w : RamanujanSelberg.Pl k)
def InIwasawaCell (g : GL (Fin N) (w.adicCompletion k)) (a : Fin N → ℤ) : Prop := ∃ b : GL (Fin N) (w.adicCompletion k),
  b.val.BlockTriangular id ∧ b⁻¹ * g ∈ RamanujanSelberg.KO w N ∧ ∀ i, Valued.v (b.val i i) = WithZero.exp (-a i)
def iwasawaExponents (g : GL (Fin N) (w.adicCompletion k)) : Fin N → ℤ := if h : ∃ a, InIwasawaCell w g a then h.choose else 0
def dl (x : ℝ) (a : Fin N → ℤ) : ℂ := ((RamanujanSelberg.q w ^ (-x * ∑ i, ((N : ℝ) - 1 - 2 * i.val) * a i) : ℝ) : ℂ)
def sphericalHeckeEigenvalue₂ (t : Fin N → ℂ) (g : GL (Fin N) (w.adicCompletion k)) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (g : _ ⧸ RamanujanSelberg.KO w N), dl w (1 / 2) (iwasawaExponents w h.out) * ∏ i, t i ^ iwasawaExponents w h.out i
def dpow (ϖ : (w.adicCompletion k)ˣ) (μ : Fin N → ℤ) (g : GL (Fin N) (w.adicCompletion k)) : Prop :=
  g.val = diagonal fun i => (ϖ ^ μ i).val
end sph
def DomLe {N : ℕ} (μ l : Fin N → ℤ) : Prop := Antitone μ ∧ Antitone l ∧ ∑ i, μ i = ∑ i, l i ∧
  ∀ j : ℕ, ∑ i with i.val < j, μ i ≤ ∑ i with i.val < j, l i
def weylNumeratorGL {N : ℕ} (l : Fin N → ℤ) (t : Fin N → ℂ) : ℂ := (of fun i j => t j ^ (l i + N - 1 - i.val)).det
def weylNumeratorSp {n : ℕ} (l : Fin n → ℤ) (t : Fin n → ℂ) : ℂ :=
  (of fun i j => t j ^ (l i + n - i.val) - t j ^ (-(l i + n - i.val))).det
def torusMean {n : ℕ} (F : (Fin n → ℂ) → ℂ) : ℂ :=
  ∫ θ in Set.pi Set.univ fun _ : Fin n => Set.Ioc (0 : ℝ) 1, F fun i => exp (2 * Real.pi * I * θ i)
def SatakeG : Prop := AllF fun k _ _ => ∀ (w : RamanujanSelberg.Pl k) (N : ℕ),
  (∀ (φ : RamanujanSelberg.G k N → ℂ) (t : Fin N → ℂ) g x, RamanujanSelberg.Sat w φ (Finset.univ.val.map t) → (∀ i, t i ≠ 0) →
    RamanujanSelberg.hecke w g φ x = sphericalHeckeEigenvalue₂ w t g * φ x) ∧
  ∀ ϖ (l : Fin N → ℤ), RamanujanSelberg.Unif w ϖ → Antitone l → ∃ (s : Finset (GL (Fin N) (w.adicCompletion k))) (c : _ → ℂ),
    (∀ g ∈ s, ∃ μ, DomLe μ l ∧ dpow w ϖ μ g) ∧
    ∀ t : Fin N → ℂ, (∀ i, t i ≠ 0) → weylNumeratorGL l t = (∑ g ∈ s, c g * sphericalHeckeEigenvalue₂ w t g) * weylNumeratorGL 0 t
section uni
variable {k : Type} [Field k] [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N : ℕ}
def IsConj : Prop := Continuous c ∧ ∀ a : k, c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)
def cpt (w : RamanujanSelberg.Pl k) : RamanujanSelberg.G k N →* GL (Fin N) (w.adicCompletion k) := GeneralLinearGroup.map
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
variable (N) in
def AdelicUnitarySubgroup : Subgroup (RamanujanSelberg.G k N) := Subgroup.closure {g | g.val * (g.val.map c)ᵀ = 1}
variable (N) in
def UnitaryRationalPoints₂ : Subgroup (AdelicUnitarySubgroup c N) := (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))).range.subgroupOf (AdelicUnitarySubgroup c N)
instance : MeasurableSpace (AdelicUnitarySubgroup c N) := borel _
variable (N) in
def UnitaryAutomorphicForms : Submodule ℂ (RamanujanSelberg.G k N → ℂ) := Submodule.span ℂ {φ | (∀ g ∉ AdelicUnitarySubgroup c N, φ g = 0) ∧ ContinuousOn φ (AdelicUnitarySubgroup c N) ∧
  (∀ (γ : UnitaryRationalPoints₂ c N) g, φ (γ.1.1 * g) = φ g) ∧ ∃ U : Subgroup (AdelicUnitarySubgroup c N), IsOpen (U : Set (AdelicUnitarySubgroup c N)) ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun u : U => fun g => φ (g * u.1.1)))}
def Stab (Y : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) : Prop := ∀ φ ∈ Y, ∀ u ∈ AdelicUnitarySubgroup c N, (fun g => φ (g * u)) ∈ Y
def IsIrreducibleUnitaryAutomorphic (Y : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) : Prop :=
  Y ≤ UnitaryAutomorphicForms c N ∧ Y ≠ ⊥ ∧ Stab c Y ∧ ∀ Y' ≤ Y, Stab c Y' → Y' = ⊥ ∨ Y' = Y
end uni
def CompactUnitaryTraceFormula : Prop := (∀ (k : Type) [Field k] [NumberField k] [IsCMField k], ∃! c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k, IsConj c) ∧
  ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (N : ℕ), IsConj c →
    (∃ C : Set (AdelicUnitarySubgroup c N), IsCompact C ∧ ∀ g : AdelicUnitarySubgroup c N, ∃ γ : UnitaryRationalPoints₂ c N, γ.1 * g ∈ C) ∧
    UnitaryAutomorphicForms c N = sSup {Y | IsIrreducibleUnitaryAutomorphic c Y} ∧
    ∀ (μ : Measure (AdelicUnitarySubgroup c N)) (D : Set (AdelicUnitarySubgroup c N)) (f : AdelicUnitarySubgroup c N → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k N → ℂ)) (T : V →ₗ[ℂ] V),
      μ.IsHaarMeasure → IsFundamentalDomain (UnitaryRationalPoints₂ c N) D μ → Continuous f → HasCompactSupport f → FiniteDimensional ℂ V →
      V ≤ UnitaryAutomorphicForms c N → (∀ φ ∈ UnitaryAutomorphicForms c N, (fun g => ∫ u, f u * φ (g * u.1) ∂μ) ∈ V) →
      (∀ φ : V, (T φ).1 = fun g => ∫ u, f u * φ.1 (g * u.1) ∂μ) →
      LinearMap.trace ℂ V T = ∫ g in D, ∑' γ : UnitaryRationalPoints₂ c N, f (g⁻¹ * γ.1 * g) ∂μ
end ArtinGalois.AutomorphicAnalyticInputs
