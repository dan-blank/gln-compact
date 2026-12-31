import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormalSubgroupDescentDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable (p : ℕ) [Fact p.Prime] {Γ n : Type} [Group Γ] [TopologicalSpace Γ] [Fintype n] [DecidableEq n]
def IsOpenSubgroupRepresentation {R : Type} [Monoid R] [TopologicalSpace R] (ρ : Γ → R) : Prop := ∃ U : OpenSubgroup Γ, ContinuousOn ρ U ∧ ρ 1 = 1 ∧ ∀ a ∈ U, ∀ b ∈ U, ρ (a * b) = ρ a * ρ b
variable (Γ) in
def MatrixCoefficientGerms : Submodule ℂ_[p] (Γ → ℂ_[p]) := .span _ {f | ∃ (m : ℕ) (ρ : Γ → Matrix (Fin m) (Fin m) ℚ_[p]) (i k : _), IsOpenSubgroupRepresentation ρ ∧ f =ᶠ[𝓝 1] fun e => algebraMap _ _ (ρ e i k)}
variable {p} (ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
def mz (ρ : Γ → Matrix n n ℚ_[p]) : Matrix n n ℂ_[p] := of fun i k => ζ fun e => algebraMap _ _ (ρ e i k)
def IsSemisimplePoint : Prop := ζ 1 = 1 ∧ (∀ f, f =ᶠ[𝓝 1] 0 → ζ f = 0) ∧ (∀ f ∈ MatrixCoefficientGerms p Γ, ∀ h ∈ MatrixCoefficientGerms p Γ, ζ (f * h) = ζ f * ζ h) ∧
  ∀ (m : ℕ) (ρ : Γ → Matrix (Fin m) (Fin m) ℚ_[p]), IsOpenSubgroupRepresentation ρ → Module.End.IsSemisimple (toLin' (mz ζ ρ))
def IsLocallyInvariantUnder (J : Subgroup Γ) (f : Γ → ℂ_[p]) : Prop := ∀ᶠ z : Γ × Γ in 𝓝 1, z.2 ∈ J → f (z.1 * z.2) = f z.1
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E)
variable {X} (U : Up X) (V : Up U.fo)
abbrev up : Subgroup U.E := D.comap U.A.N.π.toMonoidHom
abbrev MovingCuspNormalizer : Subgroup U.E := Subgroup.normalizer (Set.range fun s => U.A.N.j (U.A.N.S.c (Fin.last n) s))
abbrev nb : MovingCuspNormalizer U →* X.B := (X.M.π.comp U.A.N.π).toMonoidHom.comp (MovingCuspNormalizer U).subtype
structure Tq where
  T : Type
  [t1 : Group T] [t2 : TopologicalSpace T] [t3 : Pf T]
  S : CuspidalExtension.ProPSurfaceGroup p 0 3 T
  t : T →ₜ* V.P
  l : MovingCuspNormalizer U →ₜ* V.E
  τ : MovingCuspNormalizer U →* MulAut T
  inj : Function.Injective t
  sec : ∀ x, V.A.N.π (l x) = x
  act : ∀ x y, t (τ x y) = KernelConj V.A.N (l x) (t y)
  ex : ∀ x i, IsConj (S.c i (ofAdd (X.χ (nb U x) : ℤ_[p]))) (τ x (S.c i (ofAdd 1)))
  one : (nb U).ker ≤ τ.ker
attribute [instance] Tq.t1 Tq.t2 Tq.t3
end
end ProPGrothendieck.IR.J2
