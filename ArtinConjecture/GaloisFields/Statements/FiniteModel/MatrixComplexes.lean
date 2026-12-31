import ArtinConjecture.GaloisFields.Statements.FiniteModel.FibreComparison
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section core
variable {R : Type} [CommRing R] {rk rk' : ℕ → ℕ}

def IsCM (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R)
    (F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R) : Prop :=
  ∀ i, d' i * F i = F (i + 1) * d i

def MatrixFamiliesHomotopic (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R)
    (F G : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R) : Prop :=
  ∃ h : ∀ i, Matrix (Fin (rk' i)) (Fin (rk (i + 1))) R,
    (F 0 - G 0 = h 0 * d 0) ∧ ∀ i, F (i + 1) - G (i + 1) = d' i * h i + h (i + 1) * d (i + 1)

abbrev Cy (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (i : ℕ) : Submodule R (Fin (rk i) → R) :=
  LinearMap.ker (d i).mulVecLin

def Bd (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) : ∀ i : ℕ, Submodule R (Fin (rk i) → R)
  | 0 => ⊥
  | i + 1 => LinearMap.range (d i).mulVecLin

abbrev MatrixComplexCohomology (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (i : ℕ) : Type :=
  ↥(Cy d i) ⧸ (Bd d i).comap (Cy d i).subtype

variable {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R}
  {F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R}

theorem mulVec_mem_matrixComplexCycles (hF : IsCM d d' F) (i : ℕ) (x : Fin (rk i) → R) (hx : x ∈ Cy d i) : F i *ᵥ x ∈ Cy d' i := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [Matrix.mulVec_mulVec, hF i, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

theorem bd_map (hF : IsCM d d' F) (i : ℕ) (x : Fin (rk i) → R) (hx : x ∈ Bd d i) : F i *ᵥ x ∈ Bd d' i := by
  cases i with
  | zero =>
    simp only [Bd, Submodule.mem_bot] at hx ⊢
    rw [hx, Matrix.mulVec_zero]
  | succ i =>
    simp only [Bd, LinearMap.mem_range, Matrix.mulVecLin_apply] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨F i *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hF i]⟩

def cohomologyMapOfChainMap (hF : IsCM d d' F) (i : ℕ) : MatrixComplexCohomology d i →ₗ[R] MatrixComplexCohomology d' i :=
  Submodule.mapQ _ _ ((F i).mulVecLin.restrict (p := Cy d i) (q := Cy d' i) (fun x hx => mulVec_mem_matrixComplexCycles hF i x hx))
    (by
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
      exact bd_map hF i _ hx)

theorem IsCM.map {A : Type} [CommRing A] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A} {F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) A}
    (h : IsCM d d' F) (φ : A →+* R) :
    IsCM (fun i => (d i).map φ) (fun i => (d' i).map φ) (fun i => (F i).map φ) := by
  intro i
  simp only
  rw [← Matrix.map_mul, ← Matrix.map_mul, h i]
end core


end ArtinGalois.Fam
