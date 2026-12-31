import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplaneCocycleStatement

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith Ctx Mod Pt)
def D2 {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F) : Subgroup F :=
  ⁅⁅V, V⁆.topologicalClosure, ⁅V, V⁆.topologicalClosure⁆.topologicalClosure
def Z2 (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] : Set F := {z | ∀ y, z * y * z⁻¹ * y⁻¹ ∈ D2 (⊤ : Subgroup F)}
variable (p : ℕ) [Fact p.Prime]
def CocycleModuloGivesClass : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    M.V = ⊤ →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → ∃ n ∈ Z2 X.F, cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1) * n) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) → Z2 X.F ⊆ W → factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 → (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∃ x, z.Cl x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1))
section
variable (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
def xM : M := algebraMap (RatFunc (Qb p)) M RatFunc.X
variable {M}
def LiesOverAndFixes₂ (σ : padicAbsGaloisGroup p) (τ : RingAut (AlgebraicClosure M)) (B : Finset (AlgebraicClosure M)) : Prop :=
  (∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ (σ c)) ∧ ∀ z ∈ B, τ z = z
def IsWeightOneUnramifiedHom (S : Finset (Place (Qb p) M)) {h : ℕ} (c : Fin h → ℂ_[p]) (P : GaM M → Fin h → ℤ_[p]) : Prop :=
  (∀ i, IsHom p ⊤ fun γ => P γ i) ∧ (∀ γ, FixesMaxProPUnramifiedOutside p S γ → P γ = 0) ∧ ∃ B, ∀ σ τ, LiesOverAndFixes₂ p σ τ B → ∀ γ γ' : GaM M,
    (∀ z, γ' (τ z) = τ (γ z)) → form c (P γ') = chi p σ * σ • form c (P γ)
def HasAssociatedForm {h : ℕ} (c : Fin h → ℂ_[p]) (P : GaM M → Fin h → ℤ_[p]) (g : M) : Prop :=
  CrossedProductTowers.LogFormPullbackAt p (algebraMap M (AlgebraicClosure M) (xM p M)) (fun (γ : GaM M) z => γ z) Set.univ c P ![1] ![algebraMap M _ g]
variable (M)
def PointsAndDerivationsExist : Prop := (∃ (n : ℕ) (G : GaussField₂ p n) (io : AlgebraicClosure M →+* G.CC), (∀ s, io (algebraMap (Qb p) _ s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧
    io (algebraMap M _ (xM p M)) ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io (algebraMap M _ (xM p M)))) ∧
  ∀ (n : ℕ) (G : GaussField₂ p n) (io : AlgebraicClosure M →+* G.CC), (∀ s, io (algebraMap (Qb p) _ s) = G.io (algebraMap (Qb p) ℂ_[p] s)) →
    io (algebraMap M _ (xM p M)) ∉ G.C' → isAlgebraicOverSubfield G.FF (io (algebraMap M _ (xM p M))) →
    (∃ q : G.De → GaM M, G.HoldsOnOpenGaussSubgroup fun σ => ∀ z, σ.1 (io z) = io (q σ z)) ∧
    (∀ B : Finset (AlgebraicClosure M), ∃ L x0 F, ∃ (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin n → G.CC → G.CC), isLogDerivations (G.ext hL) D ∧ ∀ z ∈ B, io z ∈ L) ∧
    ∀ L x0 F (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) D, isLogDerivations (G.ext hL) D → io (algebraMap M _ (xM p M)) ∈ L →
      (∃ k, D k (io (algebraMap M _ (xM p M))) ≠ 0) ∧
      (∀ z : M, io (algebraMap M _ z) ∈ L → ∀ k, D k (io (algebraMap M _ z)) = io (algebraMap M _ (dx (Qb p) M z)) * D k (io (algebraMap M _ (xM p M)))) ∧
      ∀ L' x1 F' (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') D', isLogDerivations (G.ext hL') D' → ∀ k, ∀ s ∈ L, s ∈ L' → D' k s = D k s
def WeightOneHomHasAssociatedForm : Prop := p ≠ 2 → ∀ (S : Finset (Place (Qb p) M)) h (c : Fin h → ℂ_[p]) P, IsWeightOneUnramifiedHom p S c P →
  (∃ g, HasAssociatedForm p c P g ∧ (S = ∅ → g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M))) ∧
  ∀ S' h' (c' : Fin h' → ℂ_[p]) P' g g', IsWeightOneUnramifiedHom p S' c' P' → HasAssociatedForm p c P g → HasAssociatedForm p c' P' g' → (g = g' ↔ ∀ γ, form c (P γ) = form c' (P' γ))
variable (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M'] [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M']
end
variable (k k' G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
end ProPGrothendieck.MetabelianQuotients
