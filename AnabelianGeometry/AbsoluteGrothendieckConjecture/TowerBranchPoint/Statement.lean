import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PointClassEigensectionValues : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    z.Alg A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₃ T.toPre0 z.G io →
    ∑ j, z.G.θ j * io (g j) = 0 → ∃ x q, IsZeroWithClass₂ T.toPre0 z g B U io x q
def PointFormValueAtZero : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X),
    (∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F), IsPt T.toPre0 M.V G io q →
      ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK), (fun v => form c (M.ab v)) ∈ WeightOneHomomorphisms A M.V →
        T.IsFormOfHomomorphism M.V (fun v => form c (M.ab v)) g → ∀ k,
          G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = io g * d k) ∧
    ∀ (z : Pt M) (g : Fin (M.d + 1) → T.KK) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), z.Alg A →
      OmZ T.toPre0 z g → IsPt T.toPre0 M.V z.G io q →
      (∑ j, z.G.θ j * io (g j) = 0 ↔ ∀ k, ∑ j, z.G.θ j * Ept z q j k = 0) ∧
      (∑ j, z.G.θ j * io (g j) = 0 → g ≠ 0 → Two T.toPre0 M.V ∧
        ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 → ∑ l, z.G.θ l * io (Dx (g l)) ≠ 0 ∧
          ∀ j k, Ept z q j k = - (io (g j) * io (g k)) / ∑ l, z.G.θ l * io (Dx (g l)))
def LimitClassHasPlaceCocycle : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : Mod X) (z : Pt M) (zn : ℕ → Pt M)
    (e : ℕ → Fin (M.d + 1) → ℕ) (J : Finset (Fin (M.d + 1))) (𝒰 : Ultrafilter ℕ) (g : Fin (M.d + 1) → T.KK)
    (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : ℕ → (T.KK →+* z.G.CC)) (x : ℕ → z.G.CC)
    (q : ℕ → z.G.De → X.F) (κ : z.G.CC) (O : Place (Qb p) T.KK) (a : Fin (M.d + 1) → ℂ_[p]),
    Dat T.toPre0 z g B U → Scl z zn e → Shr 𝒰 (J : Set (Fin (M.d + 1))) e → TendsToPlace 𝒰 (fun N => io N) O →
    Tendsto x 𝒰 (𝓝 κ) →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsZeroWithClass₂ T.toPre0 (on z (zn N)) (fun j => (p : T.KK) ^ e N j * g j) B U (io N) (x N) (q N)) →
    (κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j) → ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ f : T.E,
      (f : ArithSemidirectProduct₂ A).left ∈ M.V ∧ gl (f : ArithSemidirectProduct₂ A) = (u : padicAbsGaloisGroup p) ∧ Fix T.toPre0 O f ∧ ∀ j ∈ J,
        form (z.c j) (M.ab (f : ArithSemidirectProduct₂ A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) ∧
    ∀ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex → (∀ u ∈ H, ∀ f : T.E, (f : ArithSemidirectProduct₂ A).left ∈ M.V →
      gl (f : ArithSemidirectProduct₂ A) = (u : padicAbsGaloisGroup p) → Fix T.toPre0 O f → ∀ j ∈ J,
        form (z.c j) (M.ab (f : ArithSemidirectProduct₂ A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j) →
      κ = ∑ j ∈ J, z.G.θ j * z.G.io (a j)

def VanishingCuspClass : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M) (c : Fin X.n) (t y : X.F)
    (U : Subgroup X.F), 2 ≤ X.n → z.Alg A → IsCuspGeneratorAtLevel M c t y U → (∃ α H, CuspCocycleIsCoboundary z y α H) ∧ ∀ α H, CuspCocycleIsCoboundary z y α H →
      (∀ α' H', CuspCocycleIsCoboundary z y α' H' → α' = α) ∧ z.Cl (lin z α) ∧ ∃ w ∈ z.K (lin z α),
        ∀ l : X.F → ℤ_[p], IsHom p M.V l → ∑ r, W72.ev0 w r * z.G.zp (l (M.b r)) = z.G.zp (l y)
def DepthZeroStepCuspValues : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M), 2 ≤ X.n → z.Alg A →
    ∃ (M' : Mod X) (z' : Pt M') (s : Step z z'), s.k = 0 ∧ M'.IsFull ∧ z'.Alg A ∧
      ∀ (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) α H, IsCuspGeneratorAtLevel M c t y U → CuspCocycleIsCoboundary z y α H → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N in atTop, ∃ v ∈ Submodule.span z'.G.CC
          {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' (lin z α) ∧ ∃ w' ∈ (s.pt N).K x', v = W72.ev0 w'},
          ∀ i, ‖∑ r, v r * z'.G.zp (M'.ab (M'.b r) i) - z'.G.zp (M'.ab y i)‖ ≤ ε

end
end AbsoluteGrothendieck.W82
