import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.LineDifferences

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter
open scoped NNReal

namespace Germ

variable [Datum] {ι κ α : Type} [Fintype ι] [Fintype κ] [dec : DecidableEq κ] (o : Germ ι) (M : Mesh ι) {f g : (ι → Hs) → ℝ} {a b : Pt ι → ℝ}

def cl (f : (ι → Hs) → ℝ) : o.R := Classical.epsilon (o.Has 0 fun z => (ℓ : ℝ≥0) ^ f z)

theorem cl_eq {c} (h : o.Has 0 (fun z => (ℓ : ℝ≥0) ^ f z) c) : o.cl f = c := by
  have k : o.Has 0 (fun z => (ℓ : ℝ≥0) ^ f z) (o.cl f) := Classical.epsilon_spec ⟨_, h⟩
  simpa [sub_eq_zero] using prod_eq_zero (n := 1) (f := fun _ _ => 1) (fun _ => k) (fun _ => h) (fun _ => by is_fn) (by simp) (by simp)

@[simp] theorem cl_zero : o.cl (fun _ => 0) = 0 := o.cl_eq (by simpa using Has.one)

abbrev hat (x : Pt ι) : o.R := o.cl fun z => M.hat x (pos ∘ z)

def linear : (Pt ι → ℝ) →ₗ[ℝ] o.R := ∑ x ∈ M.around o.v, (LinearMap.proj x : (Pt ι → ℝ) →ₗ[ℝ] ℝ).smulRight (o.hat M x)

theorem linear_apply : o.linear M a = ∑ x ∈ M.around o.v, a x • o.hat M x := by simp [linear]

def kernel (F : (κ → Pt ι) → ℝ) : o.R :=
  ∑ x ∈ Fintype.piFinset fun _ => (M.finite o.v).toFinset, F x • ∏ k, o.cl fun z => M.hat (x k) (pos ∘ z)

theorem kernel_eq (F : (κ → Pt ι) → ℝ) : o.kernel M F = ∑ x ∈ Fintype.piFinset fun _ => M.around o.v, F x • ∏ k, o.hat M (x k) := rfl

variable (κ) in
@[simps] def kernelMap : ((κ → Pt ι) → ℝ) →ₗ[ℝ] o.R where
  toFun := o.kernel M
  map_add' _ _ := by simp [kernel, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [kernel, mul_smul, Finset.smul_sum]

theorem kernel_pure (a : κ → Pt ι → ℝ) : o.kernel M (fun x => ∏ k, a k (x k)) = ∏ k, o.linear M (a k) := by
  simp only [kernel_eq, linear_apply, Finset.prod_univ_sum, Finset.prod_smul]

variable (ι) in
def fineMeshFilter : Filter (Mesh ι) := ⨅ a : {a // IsPiecewiseLinear a}, 𝓟 {M | M.Linear a.1}

instance : (fineMeshFilter ι).NeBot := by
  classical
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {s} h => (exists_mesh (h.toFinset.image (↑)) (by simp +contextual)).imp fun M l => ?_
  exact Set.mem_iInter₂.2 fun a m => l _ (Finset.mem_image_of_mem _ (by simpa))

def Quadratic (f : (ι → Hs) → ℝ) (c : o.R) : Prop := ∀ᶠ M in fineMeshFilter ι, ∃ K : Pt ι → Pt ι → ℝ, (∀ y, M.Linear (K · y)) ∧ (∀ x, M.Linear (K x)) ∧
  (∀ z ∈ o.v.star, K (pos ∘ z) (pos ∘ z) = f z) ∧ o.kernel M (fun x : Fin 2 → _ => K (x 0) (x 1)) = c

namespace Quadratic

variable {o M} {c d : o.R}

private theorem linear_add (h : M.Linear a) (k : M.Linear b) : M.Linear fun z => a z + b z := fun z => by
  beta_reduce; rw [h z, k z, M.finsum_cell z fun x => a x + b x]; simp only [M.finsum_cell, mul_add, Finset.sum_add_distrib]

private theorem linear_mul (h : M.Linear a) (r : ℝ) : M.Linear fun z => r * a z := fun z => by
  beta_reduce; rw [h z]; simp only [mul_finsum, mul_left_comm]

theorem congr (h : o.Quadratic f c) (e : Set.EqOn f g o.v.star) : o.Quadratic g c :=
  h.mono fun _ ⟨K, l, r, h, k⟩ => ⟨K, l, r, fun z m => (h z m).trans (e m), k⟩

theorem zero : o.Quadratic 0 0 := .of_forall fun _ => ⟨0, by simp [Mesh.Linear, kernel]⟩

theorem add (h : o.Quadratic f c) (k : o.Quadratic g d) : o.Quadratic (f + g) (c + d) := by
  filter_upwards [h, k]; rintro M ⟨K, l, r, e, rfl⟩ ⟨K', l', r', e', rfl⟩
  exact ⟨K + K', fun _ => linear_add (l _) (l' _), fun _ => linear_add (r _) (r' _), by simp +contextual [e, e'], (o.kernelMap _ M).map_add ..⟩

theorem smul (h : o.Quadratic f c) (t : ℝ) : o.Quadratic (t • f) (t • c) := by
  filter_upwards [h]; rintro M ⟨K, l, r, e, rfl⟩
  exact ⟨t • K, fun _ => linear_mul (l _) t, fun _ => linear_mul (r _) t, by simp +contextual [e], (o.kernelMap _ M).map_smul t _⟩

theorem mul (h : ∀ᶠ M in fineMeshFilter ι, M.Linear a ∧ o.linear M a = c) (k : ∀ᶠ M in fineMeshFilter ι, M.Linear b ∧ o.linear M b = d) :
    o.Quadratic (fun z => a (pos ∘ z) * b (pos ∘ z)) (c * d) := by
  filter_upwards [h, k]; rintro M ⟨l, rfl⟩ ⟨r, rfl⟩
  exact ⟨(a · * b ·), fun y => by simpa only [mul_comm] using linear_mul l (b y), fun _ => linear_mul r _, by simp, by simpa using o.kernel_pure M ![a, b]⟩

theorem sum (s : Finset α) {f : α → _} {c : α → _} (h : ∀ i, o.Quadratic (f i) (c i)) : o.Quadratic (∑ i ∈ s, f i) (∑ i ∈ s, c i) :=
  Finset.sum_hom_rel zero fun i _ _ => (h i).add

end Quadratic

end Germ

end SteinbergRankThree.Picard.Minors
