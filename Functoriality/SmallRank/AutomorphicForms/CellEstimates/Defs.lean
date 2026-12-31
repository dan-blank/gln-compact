import Mathlib
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F]

abbrev FinitePrime (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
abbrev RPl (F : Type) [Field F] := F →+* ℝ
abbrev SIntegerRing₂ (S : Finset (FinitePrime F)) : Subalgebra (𝓞 F) F := Set.integer (S : Set (FinitePrime F)) F
def finitePlaceAbs₂ (v : FinitePrime F) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F v x
def finiteAbsOutside (S : Finset (FinitePrime F)) (x : F) : ℝ := ∏ᶠ (v : FinitePrime F) (_ : v ∉ S), finitePlaceAbs₂ v x
def PrimeTo (S : Finset (FinitePrime F)) (a : 𝓞 F) : Prop := a ≠ 0 ∧ ∀ v ∈ S, a ∉ v.asIdeal
def nrm (a : 𝓞 F) : ℝ := |(Algebra.norm ℤ a : ℝ)|
abbrev Arch (F : Type) [Field F] (n : ℕ) := Fin n → RPl F → ℝ
abbrev Loc (S : Finset (FinitePrime F)) (n : ℕ) := Fin n → (v : S) → v.1.adicCompletion F
abbrev Rn (S : Finset (FinitePrime F)) (n : ℕ) := Arch F n × Loc S n
def emb (S : Finset (FinitePrime F)) {n : ℕ} (r : Fin n → F) : Rn S n :=
  (fun i σ => σ (r i), fun i v => FinitePlace.embedding v.1 (r i))
def Omega (S : Finset (FinitePrime F)) (n i₀ : ℕ) : Set (Loc S n) :=
  {x | ∀ i v, ‖x i v‖ ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀}
def box (S : Finset (FinitePrime F)) (n i₀ : ℕ) (Λ : ℝ) : Set (Rn S n) :=
  {x | ‖x.1‖ ≤ Λ ∧ x.2 ∈ Omega S n i₀}
def cond {S : Finset (FinitePrime F)} {n : ℕ} (θ : AddChar (Fin n → SIntegerRing₂ S) ℂ) : Ideal (𝓞 F) where
  carrier := {a | ∀ ζ, θ (a • ζ) = 1}
  zero_mem' := fun ζ => by simp
  add_mem' := fun {a b} ha hb ζ => by rw [add_smul, AddChar.map_add_eq_mul, ha ζ, hb ζ, one_mul]
  smul_mem' := fun c a ha ζ => by rw [smul_eq_mul, mul_comm, mul_smul]; exact ha _
def den (S : Finset (FinitePrime F)) {n : ℕ} (β : Matrix (Fin n) (Fin n) F) : Ideal (𝓞 F) where
  carrier := {a | ∀ i j, (a : F) * β i j ∈ SIntegerRing₂ S}
  zero_mem' := fun i j => by simp
  add_mem' := fun {a b} ha hb i j => by
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, add_mul]; exact add_mem (ha i j) (hb i j)
  smul_mem' := fun c a ha i j => by
    rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_assoc]
    exact mul_mem ((SIntegerRing₂ S).algebraMap_mem c) (ha i j)

def Prop46 (S : Finset (FinitePrime F)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → F) → P → ℂ) (M : ℝ) : Prop :=
  DenseRange (emb S (n := n)) ∧ ∃ Cx : Rn S n → P → ℂ, Continuous (Function.uncurry Cx) ∧
    (∀ r p, Cx (emb S r) p = c r p) ∧ ∃ C : ℝ, ∀ x p, ‖Cx x p‖ ≤ C * (2 + ‖x.1‖ + sz p) ^ M

def entrySupNorm {m : Type} [Fintype m] (A : Matrix m m ℝ) : ℝ := ‖(fun i j => A i j : m → m → ℝ)‖
abbrev ArchimedeanComponent₃ (F : Type) [Field F] (n : ℕ) := RPl F → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
def gnorm {n : ℕ} (g : ArchimedeanComponent₃ F n) : ℝ := ⨆ σ, max (entrySupNorm (g σ)) (entrySupNorm (g σ)⁻¹)

def minor {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (s : Fin n → Fin n ⊕ Fin n) : F :=
  ((fromCols c c').submatrix id s).det
def htH {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) : ℝ := ∏ σ : RPl F, ⨆ s, |σ (minor c c' s)|
def lastRows {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F) :
    Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromCols ((T : ℝ) • c.map σ) ((T : ℝ)⁻¹ • c'.map σ) * g σ
def gram {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F) :
    Matrix (Fin n) (Fin n) ℝ := lastRows c c' T g σ * (lastRows c c' T g σ)ᵀ
def rowsFrom {n : ℕ} {R : Type} (a : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix {i : Fin n // k ≤ i.1} (Fin n) R := a.submatrix Subtype.val id
def wedgeF {n : ℕ} (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (k : ℕ) : ℝ :=
  ⨆ s : {i : Fin n // k ≤ i.1} → Fin n, finitePlaceAbs₂ v ((rowsFrom a k).submatrix id s).det
def finiteTorusAbs {n : ℕ} (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (i : Fin n) : ℝ :=
  wedgeF v a i / wedgeF v a (i + 1)
def wedgeR {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F)
    (a : Matrix (Fin n) (Fin n) F) (k : ℕ) : ℝ :=
  √(rowsFrom (a.map σ) k * (gram c c' T g σ)⁻¹ * (rowsFrom (a.map σ) k)ᵀ).det
def realTorusAbs {n : ℕ} (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (σ : RPl F)
    (a : Matrix (Fin n) (Fin n) F) (i : Fin n) : ℝ :=
  wedgeR c c' T g σ a i / wedgeR c c' T g σ a (i + 1)

end CellEstimates
end
end
section
open Matrix
noncomputable section
namespace CellEstimates

theorem d_det_mul_sum {R m n : Type} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n]
    (X : Matrix m n R) (B : Matrix n m R) :
    (X * B).det = ∑ s : m → n, (∏ j, B (s j) j) * (X.submatrix id s).det := by
  classical
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem d_rows_mul {R : Type} [CommRing R] {n : ℕ} (a b : Matrix (Fin n) (Fin n) R) (k : ℕ)
    (s : {i : Fin n // k ≤ i.1} → Fin n) :
    (rowsFrom (a * b) k).submatrix id s = rowsFrom a k * b.submatrix id s := by
  ext; simp [rowsFrom, mul_apply]

theorem d_exists_minor {R : Type} [Field R] {n : ℕ} (a : Matrix (Fin n) (Fin n) R)
    (ha : a.det ≠ 0) (k : ℕ) : ∃ s : {i : Fin n // k ≤ i.1} → Fin n,
      ((rowsFrom a k).submatrix id s).det ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := d_rows_mul a a⁻¹ k (fun i => i.1)
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ha)] at h1
  have h2 := d_det_mul_sum (rowsFrom a k) (a⁻¹.submatrix id fun i : {i : Fin n // k ≤ i.1} => i.1)
  rw [← h1] at h2
  have h3 : (rowsFrom (1 : Matrix (Fin n) (Fin n) R) k).submatrix id
      (fun i : {i : Fin n // k ≤ i.1} => i.1) = 1 := by
    ext i j; simp [rowsFrom, one_apply, Subtype.ext_iff]
  simp [h3, h] at h2

theorem d_unip_aux {R : Type} [Field R] {n : ℕ} (ν : Matrix (Fin n) (Fin n) R) (k j : Fin n)
    (hj : j ≤ k) (ih : ∀ i > k, ∀ j ≤ i, ν i j = if i = j then 1 else 0) :
    ((rowsFrom ν k).submatrix id fun i => if i.1 = k then j else i.1).det = ν k j := by
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single ⟨k, le_rfl⟩]
    · simp [rowsFrom]
    · intro i _ hi
      have h1 : i.1 ≠ k := fun h => hi (Subtype.ext h)
      have h2 : i.1 > k := lt_of_le_of_ne i.2 h1.symm
      simp [rowsFrom, h1, ih _ h2]
    · simp
  · intro i i' hii
    have h1 : i'.1 < i.1 := hii
    have h2 : i.1 > k := lt_of_le_of_lt (show k ≤ i'.1 from i'.2) h1
    simp only [rowsFrom, submatrix_apply, id]
    split_ifs with h
    · rw [ih _ h2 _ (hj.trans h2.le), if_neg (hj.trans_lt h2).ne']
    · rw [ih _ h2 _ h1.le, if_neg h1.ne']

end CellEstimates
end
end
