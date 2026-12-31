import GaussianModel.SteinbergRankThree.Adic.Ordinary

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Topology Matrix
open Fintype (card)
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {ι κ μ : σ → Type} {K : Lin} [Tensor K] [AdicAction σ K] (R : Chart ι) (R' : Chart κ)
  {a b : ∀ i, Matrix (ι i) (ι i) Cl}

theorem ordMap_eq (h : Ordinary a) : ordMap K R a = AdicAction.matrices.act (R.kernel a) := by simp [ordMap, h]

theorem ordMap_of_not (h : ¬Ordinary a) : ordMap K R a = 0 := by simp [ordMap, h]

theorem ordMap_congr (e : ∀ᶠ i in σ.𝒰, a i = b i) : ordMap K R a = ordMap K R b := by
  by_cases h : Ordinary a
  · rw [ordMap_eq _ h, ordMap_eq _ (h.congr e), Matrices.act_congr _ R h (h.congr e) e]
  · rw [ordMap_of_not _ h, ordMap_of_not _ fun k => h (k.congr (e.mono fun _ => .symm))]

theorem ordMap_null (n : NullMatrix a) : ordMap K R a = 0 := by
  by_cases h : Ordinary a; exacts [(ordMap_eq R h).trans (AdicAction.act_null R h n), ordMap_of_not R h]

@[simp] theorem ordMap_zero : ordMap K R (fun _ => 0) = 0 := ordMap_null R .zero

theorem ordMap_add (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordMap K R fun i => a i + b i) = ordMap K R a + ordMap K R b := by
  rw [ordMap_eq _ h, ordMap_eq _ k, ordMap_eq _ (h.add k), Matrices.act_add _ R h k]

theorem ordMap_sub (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordMap K R fun i => a i - b i) = ordMap K R a - ordMap K R b := by
  simp [eq_sub_iff_add_eq, ← ordMap_add R (h.sub k) k]

@[simp] theorem ordMap_neg : (ordMap K R fun i => -a i) = -ordMap K R a := by
  by_cases h : Ordinary a
  · simpa using ordMap_sub (K := K) R .zero h
  · rw [ordMap_of_not R h, ordMap_of_not R fun k => h (by simpa using k.neg), neg_zero]

theorem ordMap_mul [∀ i, Fintype (ι i)] (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordMap K R fun i => a i * b i) = ordMap K R a * ordMap K R b := by
  rw [ordMap_eq _ h, ordMap_eq _ k, ordMap_eq _ (h.mul k), Matrices.act_mul _ R h k]

@[simp] theorem ordMap_one_mul [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a) : ordMap K R (fun _ => 1) * ordMap K R a = ordMap K R a := by
  by_cases h : Ordinary a; exacts [by simp [← ordMap_mul R .one h], by simp [ordMap_of_not R h]]

@[simp] theorem ordMap_mul_one [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a) : ordMap K R a * ordMap K R (fun _ => 1) = ordMap K R a := by
  by_cases h : Ordinary a; exacts [by simp [← ordMap_mul R h .one], by simp [ordMap_of_not R h]]

@[simp] theorem ordMap_unit : ordMap K (.unit σ) (fun _ => 1) = 1 := (ordMap_eq _ .one).trans (Matrices.act_unit _)

theorem on_ordMap (a) : On R.sites (ordMap K R a).graph := by
  by_cases h : Ordinary a; exacts [ordMap_eq (K := K) R h ▸ Matrices.on_act _ R h, ordMap_of_not (K := K) R h ▸ Class.HasMap.zero]

@[simp] theorem perm_ordMap (g a) : (perm g).onMap (ordMap K R a) = ordMap K (R.move g) a := by
  by_cases h : Ordinary a
  · rw [ordMap_eq _ h, ordMap_eq _ h]; exact Lin.Map.graph_injective (by simpa using (AdicAction.matrices (K := K)).perm_act R g h)
  · simp [ordMap_of_not _ h]

theorem ordMap_kronecker (d) {b : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordMap K (R.tens R' d) fun i => a i ⊗ₖ b i) = ordMap K R a * ordMap K R' b := by
  rw [ordMap_eq _ h, ordMap_eq _ k, ordMap_eq _ (h.kronecker k), Matrices.act_tens _ R R' d h k]

variable {R R'} in
theorem ordMap_of_links (e : ∀ i, κ i ≃ ι i) (l : ∀ i u v x y, R'.Links u v x y ↔ R.Links (e i u) (e i v) x y) (a : ∀ i, Matrix (ι i) (ι i) Cl) :
    (ordMap K R' fun i => (a i).submatrix (e i) (e i)) = ordMap K R a := by
  by_cases h : Ordinary a
  · rw [ordMap_eq _ h, ordMap_eq _ (h.submatrix ..), Chart.kernel_eq (a := a) (b := fun i => (a i).submatrix (e i) (e i)) (fun i => e i) l (fun _ _ _ => rfl) (by simp)]
  · rw [ordMap_of_not _ h, ordMap_of_not _ fun k => h (by simpa using k.submatrix (fun i => (e i).symm) fun i => (e i).symm)]

variable [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)] {R R'}

end SteinbergRankThree
