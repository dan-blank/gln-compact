import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X X' : ClosedCurveField p}
variable (X l) in
structure SheetWithZero where
  τ : ℕ → X.Ω
  b : X.Ω
  V : X.ValuationRings
  ρ : Qb p
  c : ℤ_[p]
  cl : ℤ_[l]
  φ : ℕ → ℂ_[p]
  z : ℂ_[p]
variable (A : CurveWithCusps X) (A' : CurveWithCusps X') (η : ℕ → Qb p) (e : X.Au → ℤ_[p]) (f : X.Au → ℤ_[l]) (d : SheetWithZero l X)
def SheetWithZero.P : Set X.ValuationRings := PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) d.V d.ρ d.b
def IsZeroSheetForClasses : Prop := (∀ m ≠ 0, ∀ n, d.τ (n * m) ^ m = d.τ n) ∧ d.τ 0 = 1 ∧ A.Lo (d.τ 1) d.V d.ρ d.b e d.c d.φ ∧ A.IsKummerClassOnSheet (d.τ 1) d.V d.ρ d.b η f d.cl (fun _ _ w => ‖w - 1‖ < 1) ∧ ‖d.z‖ ≤ ‖d.ρ‖ ∧ IsSimpleZeroOfDlogForm d.c d.φ d.z
def IsInertiaFixingClasses (g : X.Au) : Prop := A.NormalisesGroupAndCusps g ∧ X.res g ∈ padicInertiaSubgroup p ∧ (∀ m, X.res g (X.ζ m) = X.ζ m) ∧ cj ℤ_[p] g e = e ∧ cj ℤ_[l] g f = f
def SheetWithZero.FixesPlaceAndRoots (g : X.Au) : Prop := g • d.V = d.V ∧ ∀ n, g (d.τ n) = d.τ n
def HasValuesAtZero (g : X.Au) (x : ℤ_[p]) (y : ℤ_[l]) : Prop := ∃ u ∈ A.J, ∃ a a' a'', d.FixesPlaceAndRoots (u⁻¹ * g) ∧ HasKummerExponent X.ζ (X.res g) d.z a ∧ HasKummerExponent X.ζ (X.res g) (NormedSpace.exp (ser d.φ d.z)) a' ∧ HasKummerExponent η (X.res g) d.z a'' ∧ x = e u - d.c * a - a' ∧ y = f u - d.cl * a''
def MatchAlongGraph (R : Subgroup (X.Au × X'.Au)) {M : Type} (e : X.Au → M) (e' : X'.Au → M) : Prop := ∀ g ∈ R, g.1 ∈ A.J → e g.1 = e' g.2
end
def L1 : Prop := ForallCurvesWithCusps fun p _ X A => ∀ t V ρ b, A.IsDiscSheet₂ t V ρ b → A.AllClassesExpandOnSheet t V (p ^ 2 * ρ) b ∧ ∀ (l : ℕ) [Fact l.Prime] η f, IsCompatibleRootsOfUnity₃ l η → A.IsPadicClass l f → (∃ c, A.IsKummerClassOnSheet t V ρ b η f c fun _ _ w => ‖w - 1‖ < 1) ∧
  ∀ c R, A.IsKummerClassOnSheet t V ρ b η f c R → (c = 0 ↔ A.Z0 V f) ∧ ∀ s ∈ A.J, ∀ x : ℤ_[l], s • V = V → (∀ m y, y ^ l ^ m = t → s y = X.c (η m) ^ x.appr m * y) → f s = c * x
def L2 : Prop := ForallCurvesWithCusps fun p _ X A => ∀ t V ρ b e c φ, A.Lo t V ρ b e c φ → (∀ ρ' b' c' φ', A.Lo t V ρ' b' e c' φ' → c = c' ∧ φ = φ') ∧ (∀ (a : ℤ_[p]) e' c' φ', A.Lo t V ρ b e' c' φ' → A.Lo t V ρ b (e + a • e') (c + a * c') (φ + zC p a • φ')) ∧
  (∀ A₁ ρ' b', A.IsCoveringWithSameCusps A₁ → ‖ρ'‖ ≤ ‖ρ‖ → A₁.IsDiscSheet₂ t V ρ' b' → A₁.Lo t V ρ' b' (Set.indicator A₁.J e) c φ) ∧ (∀ g, A.NormalisesGroupAndCusps g → A.Lo (g t) (g • V) (X.res g ρ) (g b) ((X.χ g).1 • cj ℤ_[p] g e) c fun k => X.res g • φ k) ∧
  ∀ t' ρ' b', A.IsDiscSheet₂ t' V ρ' b' → ∃ u : Qb p, u ≠ 0 ∧ ∀ e' a, A.HasValueAtPlace₅ t V e' a ↔ A.HasValueAtPlace₅ t' V e' (u * a)
def LocalExpansionComparison : Prop := ForallCurvesWithCusps fun p _ X A => ∀ t a V ρ b e c φ B, A.Lo (t - X.c a) V ρ b e c φ → IsUnramifiedContinuousRep X t B A.J (fun s => !![1, zC p (e s); 0, 1]) → ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V ρ b, X.ev W t ∉ B →
  (X.ev W t - a : Qb p) * cr X t 1 (fun s => zC p (e s)) W = zC p c + ser (th φ) (X.ev W t - a : Qb p) ∧ (W = V → cr X t 1 (fun s => zC p (e s)) W = φ 1)
def ForallClassesAndZeroSheets (T : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (X : ClosedCurveField p), CurveWithCusps X → (ℕ → Qb p) → (X.Au → ℤ_[p]) → (X.Au → ℤ_[l]) → SheetWithZero l X → Prop) : Prop :=
  ForallCurvesWithCusps fun p _ X A => ∀ (l : ℕ) [Fact l.Prime] η e f d, l ≠ p → IsCompatibleRootsOfUnity₃ l η → IsZeroSheetForClasses A η e f d → T p l X A η e f d
def VH : Prop := ForallClassesAndZeroSheets fun _ _ _ _ X A η e f d => (HyperbolicCurves.HoldsNearIdentity₃ X fun g => IsInertiaFixingClasses A e f g → (∀ k, X.res g • d.φ k = d.φ k) ∧ (X.res g • d.z = d.z → ∃ x y, HasValuesAtZero A η e f d g x y)) ∧
  ∀ g g' x y x' y', IsInertiaFixingClasses A e f g → IsInertiaFixingClasses A e f g' → HasValuesAtZero A η e f d g x y → HasValuesAtZero A η e f d g' x' y' → HasValuesAtZero A η e f d (g * g') (x + x') (y + y') ∧ (g = g' → x = x' ∧ y = y')
def VertexAtZero : Prop := ForallClassesAndZeroSheets fun p l _ _ X A η e f d => ∀ w, w ^ 2 = ser (th (th d.φ)) d.z → ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ k, ∀ᶠ m in atTop, ∀ χ : X.Au → ZMod (l ^ k * p ^ m * p),
  (∀ s ∈ A.J, ∀ a : ℤ, χ s = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ e s - a ∧ (l : ℤ_[l]) ^ k ∣ f s - a) → ∃ v, IsArtinSchreierVertex A v χ ∧ v.P ⊆ d.P ∧ ∀ g x y, IsInertiaFixingClasses A e f g → X.res g ∈ U → X.res g • w = w → HasValuesAtZero A η e f d g x y →
    ∀ u ∈ A.J, (p : ℤ_[p]) ^ (m + 1) ∣ e u - x → (l : ℤ_[l]) ^ k ∣ f u - y → v.ShiftsReductionBy (u⁻¹ * g) 0
def TransportAlongGraphCoverings : Prop := ForallCurvePairsWithGraphs fun p _ X X' A A' n R => (∀ r, A.HasEulerRank r ↔ A'.HasEulerRank r) ∧ (∀ (M : Type) [AddCommGroup M] 𝓕 e, 𝓕 ≠ ⊥ → A.IsHomExtendedByZero 𝓕 e → (∀ k ∈ A.K, e k = 0) → ∃! e', A'.IsHomExtendedByZero 𝓕 e' ∧ MatchAlongGraph A R (M := M) e e') ∧
  (∀ e', A'.IsPadicClass p e' → ∃ e, A.IsPadicClass p e ∧ MatchAlongGraph A R e e') ∧ (∀ A₁, A.IsCoveringWithSameCusps A₁ → ∃ A₁' R₁, A'.IsCoveringWithSameCusps A₁' ∧ A₁.IsClosedIsomorphismGraph₂ A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧
  ∀ A₁', A'.IsCoveringWithSameCusps A₁' → A.IsCoveringGroup ((R ⊓ A₁'.J.comap (MonoidHom.snd X.Au X'.Au)).map (MonoidHom.fst _ _))
end ProPGrothendieck.CurvesOverTowers
