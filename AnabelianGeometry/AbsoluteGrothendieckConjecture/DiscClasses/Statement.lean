import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.DiscClassDeformation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.T0 Filter Topology
open AbsoluteGrothendieck.L0 (shift GaussField₂)
noncomputable section

section Ring
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

structure Rg (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) : Prop where
  np : ‖(p : CC)‖ = (p : ℝ)⁻¹
  add : ∀ i a b, β i (a + b) = β i a + β i b
  bdd : ∃ C : ℝ, ∀ i a, ‖β i a‖ ≤ C
  gen : Gen β r
abbrev br (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (a : Fin (m + 1) → Fin h → ℤ_[p]) : PS m CC :=
  ex fun i => β i (a i)
def Sys (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) : Prop :=
  ∀ i a, ∃! ξ, ξ ∈ Ξ i ∧ r i * ‖β i a - β i ξ‖ < expConvergenceRadius p
def MemLocalizationAwayS (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) : Prop := ∃ K, NLe β r x K
def MemPowerMulHolomorphic (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (a : ℤ) : Prop :=
  ∃ y ∈ HolomorphicFunctions β r, x = sK m CC ^ a * ik y
def dg (I : Fin (m + 1) →₀ ℕ) : ℕ := ∑ j : Fin m, I j.succ
def Ord (x : LeafSeriesFractionField m CC) (a : ℤ) (i : ℕ) : Prop := ∃ (B : ℕ) (g : PS m CC), x * sK m CC ^ B = ik g ∧
  ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → (I 0 : ℤ) < B + a → MvPowerSeries.coeff I g = 0
def Van (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) (n : ℤ) (i : ℕ) : Prop := ∃ (B : ℕ) (g : PS m CC),
  x * sK m CC ^ B = ik g ∧
  ∀ I : Fin (m + 1) →₀ ℕ, dg I < i → ∑ j, w j * (I j : ℤ) < B + n → MvPowerSeries.coeff I g = 0
def MemLocalizedIdealPower (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (i : ℕ) : Prop :=
  MemLocalizationAwayS β r x ∧ ∀ a, Ord x a i
def MemPowerMulHolomorphicModIdeal (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (x : LeafSeriesFractionField m CC) (a : ℤ) (i : ℕ) : Prop :=
  ∃ z, MemLocalizedIdealPower β r z i ∧ MemPowerMulHolomorphic β r (x - z) a
def NormLeModIdealPower (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (i : ℕ) (x : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ z, MemLocalizedIdealPower β r z i ∧ NLe β r (x - z) K
def EventuallyForAllEpsilon (Q : ℝ → ℕ → Prop) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N, N0 ≤ N → Q ε N
def CauchyCondition (Q : ℝ → ℕ → ℕ → Prop) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N N', N0 ≤ N → N0 ≤ N' → Q ε N N'
def Lin (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) : Prop :=
  ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)
def Tate (f : padicComplexPowerSeries p h) : Prop := ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r
def Far (Γ : Finset CC) (μ : ℝ) : Prop := ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → μ < ‖γ - γ'‖
end Ring

section Leaf
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

structure StD (r : Fin (m + 1) → ℝ) (hh : Fin R → PS m CC) (U : Fin f → Fin R → PS m CC) : Prop where
  rg : Rg L.β r
  w0 : L.w 0 = 1
  holT : ∀ i j, L.T i j ∈ HolomorphicFunctions L.β r
  hold : ∀ i, L.d i ∈ HolomorphicFunctions L.β r
  holρ : ∀ k i, L.ρ k i ∈ HolomorphicFunctions L.β r
  coeffHolomorphic : ∀ i, hh i ∈ HolomorphicFunctions L.β r
  holU : ∀ k i, U k i ∈ HolomorphicFunctions L.β r
  auxiliaryDerivationDatum : ∀ i, WeightedEulerOperator L.w (L.d i) = ∑ l, L.d l * L.T l i
  dρ : ∀ k, ∑ i, L.d i * L.ρ k i = 0
  ρth : ∀ k, ∃ c : PS m CC, ∀ i, WeightedEulerOperator L.w (L.ρ k i) + ∑ l, L.T i l * L.ρ k l = c * L.ρ k i
  hd : ∑ i, hh i * L.d i = MvPowerSeries.X 0
  hU : ∀ k l, ∑ i, U k i * L.ρ l i = if l = k then MvPowerSeries.X 0 else 0
def Cond (μ : ℝ) (r : Fin (m + 1) → ℝ) : Prop :=
  0 < μ ∧ 1 ≤ μ * r 0 ∧ ∀ (i : Fin m) a, ‖(L.w i.succ : CC) * L.β i.succ a‖ * r i.succ ≤ μ * r 0
def mn (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) : LeafSeriesFractionField m CC := ψ i * L.dK j - ψ j * L.dK i
def IsCocycleWithLocalizedMinors (r : Fin (m + 1) → ℝ) (ψ : Fin R → LeafSeriesFractionField m CC) : Prop := ψ ∈ L.W1 ∧ ∃ K, L.Bd r ψ K
def MinorsMemPowerMulHolomorphic (r : Fin (m + 1) → ℝ) (ψ : Fin R → LeafSeriesFractionField m CC) (a : ℤ) : Prop := ∀ i j, MemPowerMulHolomorphic L.β r (mn L ψ i j) a
def nr (hh : Fin R → PS m CC) (ψ : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC :=
  fun j => (sK m CC)⁻¹ * ∑ i, ik (hh i) * mn L ψ j i
def pj (U : Fin f → Fin R → PS m CC) (x : Fin R → LeafSeriesFractionField m CC) : Fin R → LeafSeriesFractionField m CC :=
  fun j => x j - (sK m CC)⁻¹ * ∑ k, (∑ i, x i * ik (L.ρ k i)) * ik (U k j)
def Split (r : Fin (m + 1) → ℝ) (μ : ℝ) : Prop := ∃ (Γ : Finset CC) (l : ℕ), ∀ ψ ∈ L.W1, ∀ a : ℤ, MinorsMemPowerMulHolomorphic L r ψ a →
  ∃ φ : CC → Fin R → LeafSeriesFractionField m CC, (∀ γ ∈ Γ, φ γ ∈ L.GrowthSpace r μ γ ∧ MinorsMemPowerMulHolomorphic L r (φ γ) (a - l)) ∧ ψ - ∑ γ ∈ Γ, φ γ ∈ L.W0
def HasHorizontalCoordinates (r : Fin (m + 1) → ℝ) : Prop := ∃ (q : ℕ) (Φ : (Fin R → LeafSeriesFractionField m CC) → Fin q → LeafSeriesFractionField m CC) (a0 : ℕ),
  (∀ ψ φ, IsCocycleWithLocalizedMinors L r ψ → IsCocycleWithLocalizedMinors L r φ → Φ (ψ + φ) = Φ ψ + Φ φ) ∧
  (∀ ψ, IsCocycleWithLocalizedMinors L r ψ → (∀ c : CC, Φ ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ) = (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • Φ ψ) ∧
    (∀ j, Φ ((ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • ψ) = (ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • Φ ψ) ∧
    (∀ k, Φ (L.na ψ) k = (sK m CC)⁻¹ * EulerDerivationFractionField L.w (Φ ψ k)) ∧
    ∀ (a : ℤ) (i : ℕ), ((∀ j l, MemPowerMulHolomorphicModIdeal L.β r (mn L ψ j l) a i) → ∀ k, Ord (Φ ψ k) (a - a0) i) ∧
      ((∀ k, Ord (Φ ψ k) a i) → ∀ j l, MemPowerMulHolomorphicModIdeal L.β r (mn L ψ j l) (a - a0) i)) ∧
  ∀ (n : ℤ) (i : ℕ) (k : Fin q), ∃ y, IsCocycleWithLocalizedMinors L r y ∧ ∀ l, Ord (Φ y l - if l = k then 1 else 0) n i
end Leaf

variable (p : ℕ) [Fact p.Prime]

def Uniq_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ),
    Rg β r →
    (∀ (y : Fin (m + 1) → CC) (κ : ℝ), 0 ≤ κ → κ < 1 → (∀ i, r i * ‖y i‖ ≤ κ * expConvergenceRadius p) →
      HasGaussNormLe r (ex y) 1 ∧ HasGaussNormLe r (ex y - 1) κ) ∧
    (∃ k : ℕ, ∀ i a, r i * ‖β i ((p : ℤ_[p]) ^ k • a)‖ < expConvergenceRadius p) ∧ (∃ Ξ, Sys β r Ξ) ∧ ∀ Ξ, Sys β r Ξ →
      (∀ (g0 : PS m CC) (K : ℝ), 0 ≤ K → HLe β r g0 K → ∃ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC,
        g0 = ∑ a ∈ Fintype.piFinset Ξ, br β a * g a ∧ ∀ a, HasGaussNormLe r (g a) K) ∧
      ∀ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC, (∀ a ∈ Fintype.piFinset Ξ, MvPowerSeries.IsRestricted r (g a)) →
        ∑ a ∈ Fintype.piFinset Ξ, br β a * g a = 0 → ∀ a ∈ Fintype.piFinset Ξ, g a = 0

def Norm_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h : ℕ) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ),
    Rg β r →
    (∀ (x : LeafSeriesFractionField m CC) (K : ℝ) (A : ℕ) (g : PS m CC), 0 ≤ K → NLe β r x K → x * sK m CC ^ A = ik g → g ∈ HolomorphicFunctions β r →
      HLe β r g (K * r 0 ^ A)) ∧
    (∀ x : LeafSeriesFractionField m CC, (∀ ε : ℝ, 0 < ε → NLe β r x ε) → x = 0) ∧
    (∀ (i : ℕ) (x : LeafSeriesFractionField m CC), (∀ ε : ℝ, 0 < ε → NormLeModIdealPower β r i x ε) → MemLocalizedIdealPower β r x i) ∧
    (∀ (i : ℕ) (a : ℤ) (x : ℕ → LeafSeriesFractionField m CC), (∀ N, MemPowerMulHolomorphicModIdeal β r (x N) a i) →
      CauchyCondition (fun ε N N' => NLe β r (x N - x N') ε) → ∃ y, MemPowerMulHolomorphic β r y a ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε) ∧
    ∀ (a : ℤ) (x : ℕ → LeafSeriesFractionField m CC), (∀ N, MemLocalizationAwayS β r (x N)) → CauchyCondition (fun ε N N' => NLe β r (x N - x N') ε) →
      (∀ i, ∃ y, MemPowerMulHolomorphicModIdeal β r y a i ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε) →
      ∃ y, MemPowerMulHolomorphic β r y a ∧ EventuallyForAllEpsilon fun ε N => NLe β r (x N - y) ε

def Base_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] [CharZero CC] (m h R f : ℕ) (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ)
    (hh : Fin R → PS m CC) (U : Fin f → Fin R → PS m CC), StD L r hh U →
    (∃ A : Module.End CC (Fin R → LeafSeriesFractionField m CC), (∀ ψ, A ψ = L.na ψ) ∧ (∀ P ψ, Polynomial.aeval A P ψ = L.pol P ψ) ∧
      ∀ (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC), c • ψ = (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ) ∧
    (∀ ψ, ψ ∈ L.W1 ↔ ∀ k, ∑ i, ψ i * ik (L.ρ k i) = 0) ∧ (∀ ψ, ψ ∈ L.W0 ↔ ∀ i j, mn L ψ i j = 0) ∧
    L.dK ≠ 0 ∧ L.W0 ≤ L.W1 ∧ Module.finrank (LeafSeriesFractionField m CC) L.W1 + f = R ∧ L.LeafThetaConnection L.dK = 0 ∧
    (∀ ψ ∈ L.W1, L.LeafThetaConnection ψ ∈ L.W1) ∧ (∀ ψ ∈ L.W0, L.LeafThetaConnection ψ ∈ L.W0) ∧
    (∀ ψ i j, mn L (L.LeafThetaConnection ψ) i j = EulerDerivationFractionField L.w (mn L ψ i j) -
      ∑ l, (ik (L.T l i) * mn L ψ l j + ik (L.T l j) * mn L ψ i l)) ∧
    (∀ ψ, (∀ ε : ℝ, 0 < ε → L.Bd r ψ ε) → ψ ∈ L.W0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ (∀ x K, NLe L.β r x K → NLe L.β r (EulerDerivationFractionField L.w x) (C * K)) ∧
      ∀ ψ K, (L.Bd r ψ K → L.Bd r (L.na ψ) (C * K) ∧ ∀ j, NLe L.β r (nr L hh ψ j) (C * K)) ∧
        ((∀ j, NLe L.β r (ψ j) K) → L.Bd r ψ (C * K) ∧ ∀ j, NLe L.β r (pj L U ψ j) (C * K))) ∧
    (∀ ψ, ψ - nr L hh ψ ∈ L.W0 ∧ pj L U ψ ∈ L.W1 ∧ (ψ ∈ L.W1 → pj L U ψ = ψ) ∧
      pj L U ψ = ∑ j, ψ j • pj L U (Pi.single j 1)) ∧
    (∀ ψ, (∃ K, L.Bd r ψ K) ↔ ∃ a, MinorsMemPowerMulHolomorphic L r ψ a) ∧
    (∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r), MinorsMemPowerMulHolomorphic L r ψ 0) ∧ ∀ ψ ∈ L.W1, MinorsMemPowerMulHolomorphic L r ψ 1 → ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)

end
end AbsoluteGrothendieck.DiscClassDeformation
