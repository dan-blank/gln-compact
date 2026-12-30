module
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Syzygy
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities Fintype Matrix
open scoped Nat

def degreeBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => degreeBound n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def Small (g : ℕ) {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) : Prop :=
  card σ + card μ + card ι ≤ g ∧ ∀ m i, Bounded g (A m i)

abbrev readIn (Λ : Type) [CommRing Λ] {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ Λ := map (Int.castRingHom Λ)

abbrev idealOver (Λ : Type) [CommRing Λ] {σ κ : Type} (f : κ → MvPolynomial σ ℤ) : Ideal (MvPolynomial σ Λ) :=
  Ideal.span (Set.range fun j => readIn Λ (f j))

variable (G : ℕ → ℕ)

def Degrees : Prop := ∀ n g, n ≤ g → degreeBound n g ≤ G g

def SyzygiesOn (P : ∀ (Λ : Type) [CommRing Λ], Prop) : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ]
  [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)), Small g A → ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)),
    Small (G g) B ∧ A * B = 0 ∧ ∀ (Λ : Type) [CommRing Λ], P Λ → IsUnit ((G g)! : Λ) →
      ∀ x, A.map (readIn Λ) *ᵥ x = 0 → ∃ z, B.map (readIn Λ) *ᵥ z = x

def Syzygies : Prop := SyzygiesOn G fun _ _ => True

def TorsionFree : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)), Small g A → ∀ (n : ℕ) (b : μ → MvPolynomial σ ℤ), n ≠ 0 →
    (∃ x, A *ᵥ x = n • b) → ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b

def Solve : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (b : μ → MvPolynomial σ ℤ), Small g A → (∀ m, Bounded g (b m)) →
  (∃ x, A.map (readIn ℚ) *ᵥ x = readIn ℚ ∘ b) →
    ∃ (N : ℕ) (x : ι → MvPolynomial σ ℤ), 0 < N ∧ N ≤ G g ∧ (∀ i, Bounded (G g) (x i)) ∧ A *ᵥ x = N • b

def NoZero : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ),
  card σ + card κ ≤ g → (∀ j, Bounded g (f j)) → (∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) →
    (((G g)! : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f)

def Saturation : Prop := ∀ (g : ℕ) (k σ κ : Type) [Field k] [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ k)
  (h F : MvPolynomial σ k), card σ + card κ ≤ g → (∀ j, (f j).totalDegree ≤ g) → h.totalDegree ≤ g →
  (∃ a, h ^ a * F ∈ Ideal.span (Set.range f)) → ∃ a ≤ F.totalDegree + G g, ∃ c : κ → MvPolynomial σ k,
    h ^ a * F = ∑ j, c j * f j ∧ ∀ j, (c j).totalDegree ≤ G g * (F.totalDegree + 1)

def SyzygiesModulo : Prop := ∀ (g : ℕ) (σ μ ι κ : Type) [Fintype σ] [Fintype μ] [Fintype ι] [Fintype κ]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ), Small g A → card κ ≤ g → (∀ j, Bounded g (f j)) →
  ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)), Small (G g) B ∧
    (∀ i j, (A * B) i j ∈ Ideal.span (Set.range f)) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) →
      ∀ x, (∀ i, (A.map (readIn Λ) *ᵥ x) i ∈ idealOver Λ f) → ∃ z, B.map (readIn Λ) *ᵥ z = x

def Regular : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (h : MvPolynomial σ ℤ), card σ + card κ ≤ g → (∀ j, Bounded g (f j)) → Bounded g h →
  (∀ x, readIn ℚ h * x ∈ idealOver ℚ f → x ∈ idealOver ℚ f) →
    ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) → ∀ x, readIn Λ h * x ∈ idealOver Λ f → x ∈ idealOver Λ f

def RegularCombination : Prop := ∀ (g : ℕ) (σ κ ν : Type) [Fintype σ] [Fintype κ] [Fintype ν]
  (f : κ → MvPolynomial σ ℚ) (h : ν → MvPolynomial σ ℚ) (n : ν → ℤ), card σ + card κ + card ν ≤ g →
  (∀ j, (f j).totalDegree ≤ g) → (∀ i, (h i).totalDegree ≤ g) →
  (∀ x, (∑ i, n i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)) → ∃ n' : ν → ℤ,
    (∀ i, (n' i).natAbs ≤ G g) ∧ ∀ x, (∑ i, n' i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)

def ChartAt {σ : Type} [DecidableEq σ] (I : Ideal (MvPolynomial σ ℤ)) (T : Finset σ) (e : T → MvPolynomial σ ℤ)
    (h : MvPolynomial σ ℤ) (x : σ → ℂ) : Prop := (∀ i, e i ∈ I) ∧ (∀ F ∈ I, h * F ∈ Ideal.span (Set.range e)) ∧
  aeval x (h * (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det) ≠ 0

def Charts : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [DecidableEq σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (T : Finset σ) (x : σ → ℂ), card σ + card κ ≤ g → (∀ j, Bounded g (f j)) → (∀ j, aeval x (f j) = 0) →
  (∃ e h, ChartAt (Ideal.span (Set.range f)) T e h x) →
    ∃ (s : T → κ) (h : MvPolynomial σ ℤ), Bounded (G g) h ∧ ChartAt (Ideal.span (Set.range f)) T (f ∘ s) h x

def Linear : Prop := Syzygies G ∧ TorsionFree G ∧ Solve G ∧ NoZero G ∧ Saturation G ∧ SyzygiesModulo G ∧
  Regular G ∧ RegularCombination G ∧ Charts G

end AbcNumberFields.Syzygy
