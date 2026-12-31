import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FrobeniusCount
structure ColouredFiniteLevelData (W : Type) where
  Q : ℝ
  B : Type
  [ag : AddCommGroup B]
  Pt : ℕ → Type
  nm : ∀ i, Pt i → B
  col : W → AddChar B ℂ
  κ : B
attribute [instance] ColouredFiniteLevelData.ag
namespace ColouredFiniteLevelData
variable {W : Type} (L : ColouredFiniteLevelData W) {n : ℕ}
def ListsNormalizedRoots (θ : AddChar L.B ℂ → Fin n → ℂ) : Prop := Finite L.B ∧ (∀ i, 0 < i → Finite (L.Pt i)) ∧ ∀ ψ, ψ ≠ 1 →
  (∀ a, ‖θ ψ a‖ = 1) ∧ ∏ a, θ ψ a = ψ L.κ ∧
    ∀ i : ℕ, 0 < i → ∑ a, θ ψ a ^ i = -((L.Q ^ (-(i : ℝ) / 2) : ℝ) : ℂ) * ∑ᶠ y : L.Pt i, ψ (L.nm i y)
variable (θ : AddChar L.B ℂ → Fin n → ℂ)
def t (h : (W → Fin n → ℂ) → ℂ) (x : L.B) : ℂ := (Nat.card L.B : ℂ)⁻¹ *
  ∑ᶠ ψ : AddChar L.B ℂ, if ∃ w, ψ * L.col w = 1 then 0 else h (fun w => θ (ψ * L.col w)) * ψ (-x)
end ColouredFiniteLevelData
variable {W : Type} {n r : ℕ}
def ps (c : Fin r → W) (s : Equiv.Perm (Fin r)) (g : W → Fin n → ℂ) : ℂ :=
  ∑ f : Fin r → Fin n, if f ∘ s = f then ∏ i, g (c i) (f i) else 0
def cas (c : Fin r → W) (s : Equiv.Perm (Fin r)) (w : W) (g : W → Fin n → ℂ) : ℂ :=
  (∑ i, ∑ j, if i ≠ j ∧ c i = w ∧ c j = w then ps c (Equiv.swap i j * s) g else 0) +
    ((Nat.card {i // c i = w} : ℂ) * n - (Nat.card {i // c i = w} : ℂ) ^ 2 / n) * ps c s g
def IsHomogeneousColourSymmetric (r : ℕ) (h : MvPolynomial (W × Fin n) ℤ) : Prop := h.IsHomogeneous r ∧
  ∀ s : W → Equiv.Perm (Fin n), MvPolynomial.rename (fun x : W × Fin n => (x.1, s x.1 x.2)) h = h
def ev (h : MvPolynomial (W × Fin n) ℤ) (g : W → Fin n → ℂ) : ℂ := MvPolynomial.aeval (fun x => g x.1 x.2) h
structure SchwingerDysonEquations (L : ℕ → ColouredFiniteLevelData W) (n D : ℕ) (θ : ∀ m, AddChar (L m).B ℂ → Fin n → ℂ) : Prop where
  rt : ∀ m, 0 < m → (L m).ListsNormalizedRoots (θ m)
  sd : ∀ (r : ℕ) (c : Fin r → W) (s : Equiv.Perm (Fin r)) (w : W), c ∘ s = c → ∃ (e : ℕ) (C δ : ℝ), 0 < e ∧ 0 < δ ∧
    ∀ m, 0 < m → e ∣ m → ∀ x, ‖(L m).t (θ m) (cas c s w) x‖ ≤ C * (L m).Q ^ (-δ)
  ms : ∀ (r j : ℕ) (h : MvPolynomial (W × Fin n) ℤ), IsHomogeneousColourSymmetric r h → j < D →
    ∃ (e : ℕ) (C δ : ℝ) (a : ℂ →₀ ℤ), 0 < e ∧ 0 < δ ∧ (∀ z ∈ a.support, ‖z‖ = 1) ∧ ∀ m, 0 < m →
      ∃ Z : Finset (L (e * m)).B, (Z.card : ℝ) ≤ C * (L (e * m)).Q ^ j ∧
        (∀ x ∉ Z, ‖(L (e * m)).t (θ _) (ev h) x‖ ^ 2 ≤ C / (L (e * m)).Q ^ (j + 1)) ∧
        ‖((∑ x ∈ Z, ‖(L (e * m)).t (θ _) (ev h) x‖ ^ 2 : ℝ) : ℂ) - a.sum fun z b => (b : ℂ) * z ^ m‖ ≤
          C * (L (e * m)).Q ^ (-δ)
structure FrobeniusPointsOverGroup where
  Y : Type
  F : Y → Y
  B : Type
  [ag : AddCommGroup B]
  S : AddMonoid.End B
  a : Y → B
attribute [instance] FrobeniusPointsOverGroup.ag
namespace FrobeniusPointsOverGroup
variable (O : FrobeniusPointsOverGroup)
def FrobeniusFixedSubgroup (m : ℕ) : AddSubgroup O.B := AddMonoidHom.eqLocus (O.S ^ m : AddMonoid.End O.B) (AddMonoidHom.id _)
def N (m i : ℕ) (x : O.B) : O.FrobeniusFixedSubgroup m :=
  if h : ∑ a ∈ Finset.range i, (O.S ^ (m * a)) x ∈ O.FrobeniusFixedSubgroup m then ⟨_, h⟩ else 0
def Pt (m : ℕ) : Type := {y : O.Y // O.F^[m] y = y}
def lv (q : ℕ) (κ : O.B) {W : Type} (col : ∀ m, W → AddChar (O.FrobeniusFixedSubgroup m) ℂ) (m : ℕ) : ColouredFiniteLevelData W where
  Q := (q : ℝ) ^ m
  B := O.FrobeniusFixedSubgroup m
  Pt i := O.Pt (m * i)
  nm i y := O.N m i (O.a y.1)
  col := col m
  κ := O.N m 1 κ
def H : Prop := ∀ i : Fin 4, {x | {z : Fin 4 → O.Y | z i = x ∧ O.a (z 0) + O.a (z 1) = O.a (z 2) + O.a (z 3) ∧
  ¬ (z 0 = z 2 ∧ z 1 = z 3) ∧ ¬ (z 0 = z 3 ∧ z 1 = z 2)}.Infinite}.Finite
def Big (q D : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ m, 0 < m → c * (q : ℝ) ^ (m * D) ≤ Nat.card (O.FrobeniusFixedSubgroup m)
def Col {W : Type} (col : ∀ m, W → AddChar (O.FrobeniusFixedSubgroup m) ℂ) : Prop := Finite W ∧ (∀ m, 0 < m → Function.Injective (col m)) ∧
  (∃ w, col 1 w = 1) ∧ ∀ m, 0 < m → ∀ w x, col m w x = col 1 w (O.N 1 m x.1)
end FrobeniusPointsOverGroup
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open MeasureTheory Filter
section Ha
variable {W : Type} [Fintype W] {n : ℕ}
abbrev ColouredTorusTuple (W : Type) (n : ℕ) := W → Fin n → ℂ
def alt (S : Fin n → ℤ) (g : Fin n → ℂ) : ℂ := Matrix.det (Matrix.of fun i j => g i ^ S j)
def rho (n : ℕ) : Fin n → ℤ := fun j => (n : ℤ) - 1 - j
def mon (b : W → Fin n → ℤ) (g : ColouredTorusTuple W n) : ℂ := ∏ w, ∏ a, g w a ^ b w a
def IsSymmetricLaurentFunction (h : ColouredTorusTuple W n → ℂ) : Prop := h ∈ Submodule.span ℂ (Set.range mon) ∧
  ∀ (s : W → Equiv.Perm (Fin n)) g, h (fun w => g w ∘ s w) = h g
def IsHomogeneousLaurentFunction (j : ℤ) (h : ColouredTorusTuple W n → ℂ) : Prop := h ∈ Submodule.span ℂ (mon '' {b | ∑ w, ∑ a, b w a = j})
def U1 (g : ColouredTorusTuple W n) : Prop := ∀ w a, ‖g w a‖ = 1
def IsSchurFunction (V : W → Fin n → ℤ) (h : ColouredTorusTuple W n → ℂ) : Prop := (∀ w, Antitone (V w)) ∧ IsSymmetricLaurentFunction h ∧
  ∀ g, U1 g → h g * ∏ w, alt (rho n) (g w) = ∏ w, alt (V w + rho n) (g w)
def IsUnitaryEqualDeterminant (g : ColouredTorusTuple W n) : Prop := U1 g ∧ ∀ w w', ∏ a, g w a = ∏ a, g w' a
def IsHaarMean (I : (ColouredTorusTuple W n → ℂ) →ₗ[ℂ] ℂ) : Prop := (∀ h, (∀ g, IsUnitaryEqualDeterminant g → h g = 0) → I h = 0) ∧ ∀ V h, IsSchurFunction V h →
  I h = if (∀ w a b, V w a = V w b) ∧ ∑ w, ∑ a, V w a = 0 then 1 else 0
def pw (w : W) (i : ℤ) (g : ColouredTorusTuple W n) : ℂ := ∑ a, g w a ^ i
end Ha
def A1 : Prop := ∀ (W : Type) [Fintype W] (n : ℕ), (∀ V : W → Fin n → ℤ, (∀ w, Antitone (V w)) → ∃ h, IsSchurFunction V h ∧ IsHomogeneousLaurentFunction (∑ w, ∑ a, V w a) h ∧
    ((∀ w a, 0 ≤ V w a) → ∃ r P, IsHomogeneousColourSymmetric r P ∧ ∀ g, U1 g → h g = ev P g)) ∧
  (∀ j (h : ColouredTorusTuple W n → ℂ), IsSymmetricLaurentFunction h → IsHomogeneousLaurentFunction j h → ∃ h' ∈ Submodule.span ℂ {s | ∃ V, IsSchurFunction V s ∧ ∑ w, ∑ a, V w a = j}, ∀ g, U1 g → h g = h' g) ∧
  ∀ (V : W → Fin n → ℤ) h, IsSchurFunction V h → ∃ h' ∈ Submodule.span ℂ {s | ∃ t : Multiset (W × ℤ), (t.map (·.2)).sum = ∑ w, ∑ a, V w a ∧
    (t.map fun x => |x.2|).sum ≤ ∑ w, ∑ a, |V w a| ∧ s = fun g : ColouredTorusTuple W n => (t.map fun x => pw x.1 x.2 g).prod}, ∀ g, U1 g → h g = h' g
def A2 : Prop := ∀ (W : Type) [Fintype W] [Nonempty W] (n : ℕ), 0 < n → ∃ I : (ColouredTorusTuple W n → ℂ) →ₗ[ℂ] ℂ, IsHaarMean I ∧
  (∀ V V' h h', IsSchurFunction V h → IsSchurFunction V' h' → I (h * star h') =
    if (∀ w a b, V w a - V' w a = V w b - V' w b) ∧ ∑ w, ∑ a, V w a = ∑ w, ∑ a, V' w a then 1 else 0) ∧
  (∀ V h w (i : ℤ), i ≠ 0 → IsSchurFunction V h → I (h * pw w i * star (h * pw w i)) =
    Nat.card {a // ∀ b, V w a + rho n a + i ≠ V w b + rho n b}) ∧
  ∀ (Ψ d : ColouredTorusTuple W n → ℂ), IsSymmetricLaurentFunction Ψ → IsSymmetricLaurentFunction d → (∃ g, IsUnitaryEqualDeterminant g ∧ d g ≠ 0) → (∀ h, IsSymmetricLaurentFunction h → 0 ≤ (I (Ψ * (h * d) * star (h * d))).re) →
    ∀ g, IsUnitaryEqualDeterminant g → 0 ≤ (Ψ g).re
def A3 : Prop := ∀ (W : Type) [Fintype W] (n : ℕ) (V : W → Fin n → ℤ) h w a b, IsSchurFunction V h → (∀ w a, 0 ≤ V w a) → V w a ≠ V w b →
  ∃ h' ∈ Submodule.span ℂ {f : ColouredTorusTuple W n → ℂ | ∃ (r : ℕ) (c : Fin r → W) (s : Equiv.Perm (Fin r)), c ∘ s = c ∧ f = cas c s w}, ∀ g, U1 g → h g = h' g
def TendsToZeroProfinitely (𝒰 : Ultrafilter ℕ) : Prop := ∀ e, 0 < e → ∀ᶠ m in (𝒰 : Filter ℕ), 0 < m ∧ e ∣ m
namespace FrobeniusPointsOverGroup
variable (O : FrobeniusPointsOverGroup) (e : AddMonoid.End O.B)
def IsProjectionWithSmallKernel (q : ℕ) (𝒰 : Ultrafilter ℕ) : Prop := e * e = e ∧ e * O.S = O.S * e ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in (𝒰 : Filter ℕ),
  (Nat.card {x : O.FrobeniusFixedSubgroup m // e x.1 = 0} : ℝ) ≤ (q : ℝ) ^ (ε * m)
def CharactersTrivialOnKernel (m : ℕ) : Set (AddChar (O.FrobeniusFixedSubgroup m) ℂ) := {ψ | ∀ x, e x.1 = 0 → ψ x = 1}
def E {W : Type} (col : ∀ m, W → AddChar (O.FrobeniusFixedSubgroup m) ℂ) (m : ℕ) (f : AddChar (O.FrobeniusFixedSubgroup m) ℂ → ℂ) : ℂ :=
  ((O.CharactersTrivialOnKernel e m).ncard : ℂ)⁻¹ * ∑ᶠ ψ ∈ O.CharactersTrivialOnKernel e m, if ∃ w, ψ * col m w = 1 then 0 else f ψ
def IsAdmissibleFrobeniusSystem (q : ℕ) (κ : O.B) : Prop := 1 < q ∧ O.S κ = κ ∧ Function.Injective O.F ∧ (∀ y, O.a (O.F y) = O.S (O.a y)) ∧
  ∃ C : ℝ, ∀ m, 0 < m → |(Nat.card (O.Pt m) : ℝ) - q ^ m| ≤ C * (q : ℝ) ^ ((m : ℝ) / 2)
end FrobeniusPointsOverGroup
def B1 : Prop := ∀ (O : FrobeniusPointsOverGroup) (W : Type) [Fintype W] (q n D : ℕ) κ (col : ∀ m, W → _) θ e 𝒰 (I : (ColouredTorusTuple W n → ℂ) →ₗ[ℂ] ℂ),
  O.IsAdmissibleFrobeniusSystem q κ → O.Col col → O.Big q D → 0 < D → SchwingerDysonEquations (O.lv q κ col) n D θ → TendsToZeroProfinitely 𝒰 → O.IsProjectionWithSmallKernel e q 𝒰 → IsHaarMean I →
  ∀ h, IsSymmetricLaurentFunction h → IsHomogeneousLaurentFunction 0 h → Tendsto (fun m => O.E e col m fun ψ => h fun w => θ m (ψ * col m w)) 𝒰 (nhds (I h))
def B2 : Prop := ∀ (O : FrobeniusPointsOverGroup) (q n n' D M : ℕ) κ θ e 𝒰, O.IsAdmissibleFrobeniusSystem q κ → O.Big q D → 0 < D → 0 < M → 0 < n' →
  SchwingerDysonEquations (O.lv q κ fun _ (_ : Unit) => 1) n D θ → TendsToZeroProfinitely 𝒰 → O.IsProjectionWithSmallKernel e q 𝒰 →
  (∀ᶠ m in (𝒰 : Filter ℕ), ∀ ψ ∈ O.CharactersTrivialOnKernel e m, ψ ≠ 1 → ∃ I : Finset (Fin n), I.card = n' ∧ (∏ a ∈ I, θ m ψ a) ^ M = 1) → n' = n
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open Filter
structure C1 (V : Type) [AddCommGroup V] (n N : ℕ) where
  O : FrobeniusPointsOverGroup
  X : Type
  F : X → X
  b : X → O.B
  e : AddMonoid.End O.B
  κ : O.B
  w : ∀ m, O.FrobeniusFixedSubgroup m →+ V
  θ : ∀ m, AddChar (O.FrobeniusFixedSubgroup m) ℂ → Fin n → ℂ
  θX : ∀ m, AddChar (O.FrobeniusFixedSubgroup m) ℂ → Fin N → ℂ
variable {V : Type} [AddCommGroup V] [Fintype V] {n N : ℕ}
def PowerSumFourierCoefficient (i : ℕ) (v : V) (g : ColouredTorusTuple (AddChar V ℂ) n) : ℂ := (Fintype.card V : ℂ)⁻¹ * ∑ ε, ε (-v) * pw ε i g
def OrderedType (V : Type) (r j : ℕ) : Set (Fin r → ℕ × V) := {t | (∀ s, 0 < (t s).1) ∧ ∑ s, (t s).1 = j}
def wt {r : ℕ} (c : ∀ r, (Fin r → ℕ × V) → ℝ) (t : Fin r → ℕ × V) : ℝ := c r t / (r.factorial * ∏ s, ((t s).1 : ℝ))
def Phi (c : ∀ r, (Fin r → ℕ × V) → ℝ) (j : ℕ) (g : ColouredTorusTuple (AddChar V ℂ) n) : ℂ := ∑ r ∈ Finset.Icc 1 j,
  (-1) ^ (r + 1) * (Fintype.card V : ℂ) ^ r * ∑ᶠ t ∈ OrderedType V r j, (wt c t : ℂ) * ∏ s, PowerSumFourierCoefficient (t s).1 (t s).2 g
namespace C1
variable (A : C1 V n N)
def SecondPointSystem : FrobeniusPointsOverGroup := { A.O with Y := A.X, F := A.F, a := A.b }
def col (m : ℕ) (ε : AddChar V ℂ) : AddChar (A.O.FrobeniusFixedSubgroup m) ℂ := ε.compAddMonoidHom (A.w m)
def cnt (m r : ℕ) (t : Fin r → ℕ × V) : ℕ := Nat.card {z : A.SecondPointSystem.Pt (m * ∑ s, (t s).1) × ∀ s, A.O.Pt (m * (t s).1) //
  (∀ s, A.w m (A.O.N m (t s).1 (A.O.a (z.2 s).1)) = (t s).2) ∧
    (A.O.N m (∑ s, (t s).1) (A.b z.1.1)).1 = A.e (∑ s, (A.O.N m (t s).1 (A.O.a (z.2 s).1)).1)}
def Sim (𝒰 : Ultrafilter ℕ) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in (𝒰 : Filter ℕ), δ * (A.O.CharactersTrivialOnKernel A.e m).ncard ≤
  {ψ ∈ A.O.CharactersTrivialOnKernel A.e m | ψ ≠ 1 ∧ ∃ a, ∃! a', A.θX m ψ a' = A.θ m ψ a}.ncard
end C1
def GG (J v : ℕ) : ℕ := 20 * J ^ 4 * v
abbrev ElementaryAbelianGroup (l d : ℕ) := Fin d → ZMod l
abbrev Sm (l d : ℕ) := Submodule (ZMod l) (ElementaryAbelianGroup l d)
structure SubspaceCoverTower (l d : ℕ) [Fact l.Prime] (n₀ N₀ : ℕ) where
  A : ∀ W : Sm l d, C1 W (l ^ (d - Module.finrank (ZMod l) W) * n₀) (l ^ (d - Module.finrank (ZMod l) W) * N₀)
  tx : ElementaryAbelianGroup l d → (A ⊥).X → (A ⊥).X
  ty : ElementaryAbelianGroup l d → (A ⊥).O.Y → (A ⊥).O.Y
  px : ∀ W, (A ⊥).X → (A W).X
  py : ∀ W, (A ⊥).O.Y → (A W).O.Y
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open Filter
section
open Polynomial
def IsAmplePrimeSet (p : ℕ) (Sg : Set ℕ) : Prop := ∀ (d e : ℕ) (P : ℤ[X]) (ε : ℝ), 0 < d → 0 < e → 0 < ε → P.Monic →
  (∀ z ∈ P.aroots ℂ, ‖z‖ ^ 2 = (p : ℝ) ^ d) → ∃ m, 0 < m ∧ e ∣ m ∧ ∀ (N : ℤ) (a : ℕ),
    (N : ℂ) = ((P.aroots ℂ).map fun z => z ^ m - 1).prod → (a : ℤ) ∣ N → (∀ r ∈ Sg, ¬ r ∣ a) →
      (a : ℝ) ≤ (p : ℝ) ^ (ε * m)
end
end PadicSections.G.FrobeniusCount
