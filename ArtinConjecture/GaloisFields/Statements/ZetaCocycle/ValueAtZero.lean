import ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SimplicialCycles
import ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.Z
structure Lvl {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) where
  S : Finset (RamanujanSelberg.Pl K)
  J : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))
  J₀ : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))
  U₀ : Subgroup (FiniteAdelicGeneralLinear₂ K N)
  le : ∀ w, J w ≤ J₀ w ∧ J₀ w ≤ RamanujanSelberg.KO w N
  max : ∀ w ∉ S, J w = RamanujanSelberg.KO w N
  mem : ∀ g, g ∈ X.U ↔ ∀ w, cpt w g ∈ J w
  mem₀ : ∀ g, g ∈ U₀ ↔ ∀ w, cpt w g ∈ J₀ w
  κ : FiniteAdelicGeneralLinear₂ K N → ℂˣ
  mul : ∀ u ∈ U₀, ∀ u' ∈ U₀, κ (u * u') = κ u * κ u'
  one : ∀ u ∈ X.U, κ u = 1
namespace Lvl
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} (Λ : Lvl X)
def Std (T : Set (RamanujanSelberg.Pl K)) (f : ∀ w : RamanujanSelberg.Pl K, Matrix (Fin N) (Fin N) (w.adicCompletion K) → ℂ) : Prop := ∀ w ∈ Λ.S,
  (w ∉ T → ∀ l, (∀ g ∈ Λ.J₀ w, g.val = l → f w l = Λ.κ (finitePlaceInclusion₂ w g)) ∧ ((∀ g ∈ Λ.J₀ w, g.val ≠ l) → f w l = 0)) ∧
  (w ∈ T → ∀ D : LocalCorrespondence.Ms (LocalCorrespondence.lf w), IsStdPsi w D.ψ → ∀ l, (∀ g ∈ Λ.J₀ w, g.val = l →
    AutZ.godementJacquetFourier D (f w) l = (Λ.κ (finitePlaceInclusion₂ w g) : ℂ)⁻¹) ∧ ((∀ g ∈ Λ.J₀ w, g.val ≠ l) → AutZ.godementJacquetFourier D (f w) l = 0))
end Lvl
def Cls (π' : Form) (X : Setup π'.K π'.f.n) (S : Finset (RamanujanSelberg.Pl π'.K)) (D : Set X.Z) (η : X.ValuedDifferentialForm X.q) : Prop :=
  (∀ σ, π'.weights σ = Finset.univ.image (X.k σ)) ∧ 4 * X.q = π'.N * (π'.N - 1) * Module.finrank ℚ π'.K ∧
  ∀ w ∉ S, ∀ j ≤ π'.N, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ η', X.Closed true η' → X.pair D η' (fun x a =>
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w π'.f.n) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin π'.f.n) (w.adicCompletion π'.K)) : _ ⧸ RamanujanSelberg.KO w π'.f.n),
        η x (a * finitePlaceInclusion₂ w h.out)) =
    (-1) ^ j * (RamanujanSelberg.q w : ℂ) ^ ((j * (π'.N - j) / 2 : ℕ) - (j * ((π'.N - 1) / 2) : ℕ) : ℤ) * (π'.euler w).coeff j * X.pair D η' η
end ArtinGalois.Z
