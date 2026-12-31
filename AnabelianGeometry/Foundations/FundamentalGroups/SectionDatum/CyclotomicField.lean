import Mathlib
noncomputable section
open Classical Finset
namespace PadicSections.G.CyclotomicNodeFunctions
structure Cy (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] where
  ε : ℕ → C
  um : IsUltrametricDist C
  nl : ‖(l : C)‖ = (l : ℝ)⁻¹
  prim : ∀ m, IsPrimitiveRoot (ε m) (l ^ m)
  pow : ∀ m, ε (m + 1) ^ l = ε m
def lp (l : ℕ) (t : ℝ) : ℝ := (l : ℝ) ^ (-t)
def pp (l a : ℕ) : ℝ := (l : ℝ) / (((l : ℝ) - 1) * (l : ℝ) ^ a)
def kc (l m x i : ℕ) : ℝ := ∑ c ∈ range m, if x % l ^ c < i % l ^ c then (l : ℝ) ^ c / (l : ℝ) ^ m else 0
section B
variable {C : Type} [NormedField C]
def IsBoundedPolynomialOnRoots {ι : Type} (n : ℕ) (f : (ι → C) → C) (A : ℝ) : Prop :=
  ∃ P : MvPolynomial ι C, (∀ k, ‖P.coeff k‖ ≤ A) ∧ ∀ T : ι → C, (∀ j, T j ^ n = 1) → f T = MvPolynomial.eval T P
def Ord (l : ℕ) {ι : Type} (h : ℕ) (f : (ι → C) → C) : Prop := ∃ A : ℝ, ∀ m, IsBoundedPolynomialOnRoots (l ^ m) f (A * (l : ℝ) ^ (h * m))
def IsPrimePowerTorsionFamily (l : ℕ) {ι : Type} (T : ι → C) : Prop := ∃ m, ∀ j, T j ^ l ^ m = 1
def cq (q : C) (i : ℕ) : C := ∏ s ∈ range i, (q ^ i - q ^ s)
def nb (q : C) (i : ℕ) (T : C) : C := (∏ s ∈ range i, (T - q ^ s)) / cq q i
def nw (q : C) (i x : ℕ) : C := cq q i / ∏ s ∈ (range (i + 1)).erase x, (q ^ x - q ^ s)
def nc (q q' : C) (f : (Fin 2 → C) → C) (i j : ℕ) : C :=
  ∑ x ∈ range (i + 1), ∑ y ∈ range (j + 1), nw q i x * nw q' j y * f ![q ^ x, q' ^ y]
end B
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
def Cy.nd (E : Cy l C) (m x y : ℕ) : Fin 2 → C := ![E.ε m ^ x, E.ε m ^ y]
def Cy.be (E : Cy l C) (V : (Fin 2 → C) → C) (m i j : ℕ) : C := nc (E.ε m) (E.ε m) V i j
def IsOrderOneVanishingBelowLine (E : Cy l C) (V : (Fin 2 → C) → C) : Prop :=
  Ord l 1 V ∧ ∀ m x y, x < l ^ m → y < l ^ m → x + y ≤ l ^ m → V (E.nd m x y) = 0
def IsIndexNearAntidiagonal (l m a b x y : ℕ) : Prop := a ≤ b ∧ b ≤ m ∧ x < l ^ m ∧ y < l ^ m ∧
  x / l ^ (m - a) + y / l ^ (m - a) = l ^ a ∧ x + y < l ^ m + l ^ (m - b)
def Cv (E : Cy l C) : Prop := ∀ m i, i < l ^ m →
  ‖cq (E.ε m) i‖ = lp l ((∑ c ∈ range m, ((i / l ^ c : ℕ) : ℝ) * (l : ℝ) ^ c / (l : ℝ) ^ m) + i * pp l (m + 1)) ∧
  ‖cq (E.ε m) i‖ ≤ lp l ((m : ℝ) * i / (l : ℝ) ^ m - 1)
def Tm (E : Cy l C) : Prop := ∀ V, IsOrderOneVanishingBelowLine E V → (∃ B, ∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ B) ∧
  (∀ m i j, i < l ^ m → j < l ^ m → i + j ≤ l ^ m → E.be V m i j = 0) ∧
  (∀ (b : ℕ) (η : ℝ), 0 < η → ∃ m₁, ∀ m ≥ m₁, ∀ i < l ^ m, ∀ j < l ^ m,
    l ^ m + l ^ (m - b) ≤ i + j → ‖E.be V m i j‖ ≤ η) ∧
  ∀ m x y b, x < l ^ m → y < l ^ m → V (E.nd m x y) ≠ 0 → ∃ k x' y', b ≤ m + k ∧ x' ≤ l ^ k * x ∧ y' ≤ l ^ k * y ∧
    l ^ (m + k) < x' + y' ∧ x' + y' < l ^ (m + k) + l ^ (m + k - b) ∧ ‖V (E.nd m x y)‖ ≤ ‖V (E.nd (m + k) x' y')‖
def Fr (E : Cy l C) : Prop := ∀ (m : ℕ) (φ : (Unit → C) → C), (∀ x < l ^ m, φ (fun _ => E.ε m ^ x) = x) →
  IsBoundedPolynomialOnRoots (l ^ m) φ l
def pos (E : Cy l C) (T : Fin 2 → C) : C :=
  if ∃ m x y, x < l ^ m ∧ y < l ^ m ∧ l ^ m < x + y ∧ T = E.nd m x y then 1 else 0
def IsAdmissibleWeight (ω : ℕ → ℕ → ℕ → ℤ) (ep : ℤ) : Prop := ∀ N x y, x < N → y < N →
  |ω N x y| ≤ 2 ∧ (N < x + y → ω N x y = 0) ∧ (0 < x + y → x + y < N → ω N x y ≤ 1) ∧
  (x ≠ 0 → y ≠ 0 → x + y < N → ω N x y = ep)
def wt (l : ℕ) (ω : ℕ → ℕ → ℕ → ℤ) (m x y : ℕ) : ℝ :=
  (∑ c ∈ range m, (ω (l ^ c) (x % l ^ c) (y % l ^ c) : ℝ) * (l : ℝ) ^ c / (l : ℝ) ^ m) + (ω 1 0 0 : ℝ) * pp l (m + 1)
def PeV (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) (e m x y : ℕ) (r : ℝ) : Prop :=
  ∃ z : ℤ, r = lp l ((z : ℝ) / ((e : ℝ) * (l : ℝ) ^ m) + wt l ω m x y) ∧
    ‖(z : ℚ_[l]) - e * (α * x + β * y)‖ ≤ ((l : ℝ) ^ m)⁻¹
def IsNonpositiveWeight (ω : ℕ → ℕ → ℕ → ℤ) : Prop := ω 1 0 0 ≤ 1 ∧ ∀ N x y, x < N → y < N → 0 < x + y → ω N x y ≤ 0
structure Act (l : ℕ) (C : Type) [NormedField C] where
  G : Type
  σ : G → C →+* C
  iso : ∀ g x, ‖σ g x‖ = ‖x‖
  ψ : G → (Fin 2 → C) → C
  int : ∀ g m, IsBoundedPolynomialOnRoots (l ^ m) (ψ g) 1
def Act.MovesWithinBound (𝒜 : Act l C) (V : (Fin 2 → C) → C) (t : ℝ) : Prop :=
  ∀ g T, IsPrimePowerTorsionFamily l T → ‖𝒜.ψ g T * 𝒜.σ g (V T) - V T‖ ≤ t
def NodeEigenvalueCondition (E : Cy l C) (𝒜 : Act l C) (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop := ∀ γ : ℝ, 0 < γ → ∃ e : ℕ, 0 < e ∧
  ∀ m x y, x < l ^ m → y < l ^ m → l ^ m < x + y → ∀ c : C, c ≠ 0 →
    (∀ g, ‖𝒜.ψ g (E.nd m x y) * 𝒜.σ g c - c‖ ≤ ‖c‖ * lp l γ) → PeV α β ω e m x y ‖c‖
def Tr (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop := α = 0 ∧ β = 0 ∧ ω = 0
structure NearSupremumData (E : Cy l C) (V : (Fin 2 → C) → C) (B δ : ℝ) (e : ℕ) (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop where
  ii : IsOrderOneVanishingBelowLine E V
  le : ∀ T, IsPrimePowerTorsionFamily l T → ‖V T‖ ≤ B
  lub : ∀ t < B, ∃ m x y, x < l ^ m ∧ y < l ^ m ∧ t < ‖V (E.nd m x y)‖
  pos : 0 < B ∧ 0 < δ ∧ 0 < e ∧ ‖e * α‖ ≤ 1 ∧ ‖e * β‖ ≤ 1
  om : ∃ ep, IsAdmissibleWeight ω ep
  dd : ∀ m a b x y, IsIndexNearAntidiagonal l m a b x y → ‖V (E.nd m x y)‖ ≤ B * lp l (min (pp l a - pp l (b + 1)) δ)
  pe : ∀ m x y, x < l ^ m → y < l ^ m → B * lp l δ < ‖V (E.nd m x y)‖ → PeV α β ω e m x y ‖V (E.nd m x y)‖
def DD (E : Cy l C) : Prop := ∀ 𝒜 α β ω ep, NodeEigenvalueCondition E 𝒜 α β ω → IsAdmissibleWeight ω ep → (ep ≠ 0 ∨ Tr α β ω) → ∀ V t, IsOrderOneVanishingBelowLine E V → 0 ≤ t →
  𝒜.MovesWithinBound V t → (∃ T, IsPrimePowerTorsionFamily l T ∧ t < ‖V T‖) → ∃ B δ e, NearSupremumData E V B δ e α β ω ∧ δ ≤ 1 ∧ t ≤ B * lp l (2 * δ)
def F1 (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ a m x y, 1 ≤ a → 1 / (l : ℝ) ^ a ≤ δ →
  x < l ^ m → y < l ^ m → B * lp l (1 / (l : ℝ) ^ a) < ‖V (E.nd m x y)‖ → a < m ∧
  (∀ c, m - a ≤ c → l ^ c < x % l ^ c + y % l ^ c ∨ m < c) ∧ |wt l ω m x y| ≤ 2 * pp l (a + 1) ∧
  ∃ I < l ^ a, I % l ≤ x / l ^ (m - a) % l ∧ ‖V (E.nd m x y)‖ ≤
    ‖V (E.nd m (I * l ^ (m - a) + x % l ^ (m - a)) ((l ^ a - 1 - I) * l ^ (m - a) + y % l ^ (m - a)))‖
def P2 (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ m x y, 1 ≤ m → 1 / (l : ℝ) ^ m ≤ δ →
  x < l ^ m → y < l ^ m → ‖V (E.nd m x y)‖ ≤ B * lp l (pp l m + 1 / (l : ℝ) ^ m)
def Lo (E : Cy l C) : Prop := ∀ V B δ e α β ω, NearSupremumData E V B δ e α β ω → ∀ m b x y, b ≤ m → x < l ^ m → y < l ^ m →
  x + y < l ^ m + l ^ (m - b) → B * lp l δ < ‖V (E.nd m x y)‖ →
  ‖V (E.nd m x y)‖ ≤ B * lp l (wt l ω m x y - 2 * pp l (b + 1))
def Gd (α β : ℚ_[l]) (ω : ℕ → ℕ → ℕ → ℤ) : Prop :=
  α * β * (α - β) ≠ 0 ∨ (β = 0 ∧ ((α = 0 ∧ IsNonpositiveWeight ω) ∨ ∃ r : ℚ, 0 < r ∧ α = r))
end PadicSections.G.CyclotomicNodeFunctions
