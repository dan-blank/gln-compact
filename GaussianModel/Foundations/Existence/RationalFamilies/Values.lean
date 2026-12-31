import GaussianModel.Foundations.Existence.Defs
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PartialTrace
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Image

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Galois Equiv Lin.Sub
variable {N X ι κ α : Type} [Hermitian N] [Constants N] {𝓕 : Set (X → ℂ)}

theorem IsRational.map [Fintype ι] [Fintype κ] {A : X → (k N).Sub ι} (h : IsRational 𝓕 A) (f : Mat ι κ) : IsRational 𝓕 fun x => (A x).map f := by
  intro ε p
  obtain ⟨m, n, φ, a, h, d⟩ := h ε p
  refine ⟨m, n, φ, fun j => f.over N * a j, h, d.mono fun x d => ?_⟩
  simpa only [map_image, Matrix.mul_sum, Matrix.mul_smul] using (dist_map_le f ..).trans d

namespace FunctionField
variable (K : FunctionField N 𝓕) [Finite ι] [Finite κ] [Finite α] {S : Set Site} {β : Type*}

include K in
theorem neBot : (cocountable : Filter X).NeBot := ⟨fun h => by
  have := rk_mono ((K.map_le_iff (f := (1 : Mat Unit Unit)) (A := ⊤) (B := ⊥)).2 (by simp [h]))
  norm_num at this⟩

section
variable {A B : K.Sub ι}

theorem le_iff : A ≤ B ↔ ∀ᵍ x, K.val A x ≤ K.val B x := by simpa using K.map_le_iff (f := 1) (A := A) (B := B)
theorem eq_iff : A = B ↔ ∀ᵍ x, K.val A x = K.val B x := by simp only [le_antisymm_iff, eventually_and, K.le_iff]
theorem val_mono (h : A ≤ B) : ∀ᵍ x, K.val A x ≤ K.val B x := K.le_iff.1 h

variable (A B)

theorem val_top : ∀ᵍ x, K.val (⊤ : K.Sub ι) x = ⊤ := by simpa [rk_eq_card] using K.rk_val (⊤ : K.Sub ι)
theorem val_bot : ∀ᵍ x, K.val (⊥ : K.Sub ι) x = ⊥ := by simpa using K.rk_val (⊥ : K.Sub ι)

theorem val_map (f : Mat ι κ) : ∀ᵍ x, K.val (A.map f) x = (K.val A x).map f := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  obtain ⟨B, e⟩ := K.exists_val ((K.rational A).map f)
  filter_upwards [e, K.val_mono (K.map_le_iff.2 (e.mono fun _ h => h.ge)), K.map_le_iff.1 (le_refl (A.map f))] with x e l l'
  exact (l.trans e.le).antisymm l'

theorem val_prod (B : K.Sub κ) : ∀ᵍ x, K.val (A.prod B) x = (K.val A x).prod (K.val B x) := by
  have H {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A : K.Sub ι) (B) (h : A ≤ B.comap f) : ∀ᵍ x, K.val A x ≤ (K.val B x).comap f := by
    simpa only [Lin.Sub.map_le_iff] using K.map_le_iff.1 (Lin.Sub.map_le_iff.2 h)
  filter_upwards [H .fst (A.prod B) A inf_le_left, H .snd (A.prod B) B inf_le_right, H .inl A (A.prod B) fun y h => by simpa using h,
    H .inr B (A.prod B) fun y h => by simpa using h] with x a b c d
  refine le_antisymm (le_inf a b) fun y h => ?_
  convert add_mem (s := K.val (A.prod B) x) (c h.1) (d h.2)
  ext (i | i) <;> simp

theorem val_sup : ∀ᵍ x, K.val (A ⊔ B) x = K.val A x ⊔ K.val B x := by
  filter_upwards [K.val_prod A B, K.val_map (A.prod B) (.fst + .snd)] with x a b
  simp only [Lin.Sub.sup_eq_map, a, b]

theorem excess_val₂ : ∀ᵍ x, exc (K.val A x) (K.val B x) = exc A B := by
  filter_upwards [K.val_sup A B, K.rk_val (A ⊔ B), K.rk_val B] with x a b c
  rw [exc, exc, ← a, b, c]

theorem dist_val : ∀ᵍ x, dist (K.val A x) (K.val B x) = dist A B := by
  filter_upwards [K.excess_val₂ A B, K.excess_val₂ B A] with x a b
  simp only [dist_eq_excess_add_excess, a, b]

theorem val_inf : ∀ᵍ x, K.val (A ⊓ B) x = K.val A x ⊓ K.val B x := by
  filter_upwards [K.val_mono (inf_le_left (a := A) (b := B)), K.val_mono (inf_le_right (a := A) (b := B)), K.excess_val₂ A B, K.rk_val (A ⊓ B),
    K.rk_val A] with x a b c d e
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at c
  exact eq_of_le_of_rk_le (le_inf a b) (by linarith)

theorem val_comap (f : Mat κ ι) : ∀ᵍ x, K.val (A.comap f) x = (K.val A x).comap f := by
  filter_upwards [K.map_le_iff.1 ((gc f).l_u_le A), K.excess_val₂ (.map f ⊤) A, K.val_map ⊤ f, K.val_top (ι := κ), K.rk_val (A.comap f)] with x a b c d e
  exact eq_of_le_of_rk_le (Lin.Sub.map_le_iff.1 a) (by rw [e, rk_comap, rk_comap, ← b, c, d])

end

def HasVal (A : K.Sub ι) (a : X → (k N).Sub ι) : Prop := ∀ᵍ x, K.val A x = a x

namespace HasVal
variable {K} {A B : K.Sub ι} {a b : X → (k N).Sub ι}

omit [Finite ι] in
theorem congr (h : K.HasVal A a) (e : ∀ᵍ x, a x = b x) : K.HasVal A b := EventuallyEq.trans h e

theorem top : K.HasVal (⊤ : K.Sub ι) fun _ => ⊤ := K.val_top
theorem bot : K.HasVal (⊥ : K.Sub ι) fun _ => ⊥ := K.val_bot

theorem inf (h : K.HasVal A a) (h' : K.HasVal B b) : K.HasVal (A ⊓ B) fun x => a x ⊓ b x := by
  filter_upwards [h, h', K.val_inf A B]; simp +contextual
theorem sup (h : K.HasVal A a) (h' : K.HasVal B b) : K.HasVal (A ⊔ B) fun x => a x ⊔ b x := by
  filter_upwards [h, h', K.val_sup A B]; simp +contextual
theorem map (h : K.HasVal A a) (f : Mat ι κ) : K.HasVal (A.map f) fun x => (a x).map f := by filter_upwards [h, K.val_map A f]; simp +contextual
theorem comap (h : K.HasVal A a) (f : Mat κ ι) : K.HasVal (A.comap f) fun x => (a x).comap f := by
  filter_upwards [h, K.val_comap A f]; simp +contextual
protected theorem perm (h : K.HasVal A a) (g) : K.HasVal (perm g A) fun x => perm g (a x) := by
  filter_upwards [h, K.val_perm g A]; simp +contextual

theorem finsetInf {s : Finset β} {A : β → K.Sub ι} {a : β → X → (k N).Sub ι} (h : ∀ i ∈ s, K.HasVal (A i) (a i)) :
    K.HasVal (s.inf A) fun x => s.inf (a · x) := by
  induction s using Finset.cons_induction with
  | empty => exact top
  | cons i s _ ih => rw [Finset.forall_mem_cons] at h; simpa using h.1.inf (ih h.2)

theorem inter {A : α → K.Sub ι} {a : α → X → (k N).Sub ι} (h : ∀ i, K.HasVal (A i) (a i)) : K.HasVal (inter A) fun x => inter (a · x) :=
  finsetInf fun i _ => h i
theorem pi {A : α → K.Sub ι} {a : α → X → (k N).Sub ι} (h : ∀ i, K.HasVal (A i) (a i)) : K.HasVal (.pi A) fun x => .pi (a · x) :=
  inter fun i => (h i).comap _
theorem reindex (h : K.HasVal A a) (e : ι ≃ κ) : K.HasVal (A.reindex e) fun x => (a x).reindex e := h.comap _
theorem prod {B : K.Sub κ} {b} (h : K.HasVal A a) (h' : K.HasVal B b) : K.HasVal (A.prod B) fun x => (a x).prod (b x) := (h.comap _).inf (h'.comap _)
theorem left (h : K.HasVal A a) : K.HasVal (A.left κ) fun x => (a x).left κ := inter fun _ => h.comap _
theorem right (h : K.HasVal A a) : K.HasVal (A.right κ) fun x => (a x).right κ := pi fun _ => h
theorem pow {A : K.Sub Unit} {a} (h : K.HasVal A a) : K.HasVal (A.pow κ) fun x => (a x).pow κ := inter fun _ => h.comap _
theorem tens {B : K.Sub κ} {b} (h : K.HasVal A a) (h' : K.HasVal B b) : K.HasVal (A.tens B) fun x => (a x).tens (b x) := h.left.inf h'.right

theorem rk_eq (h : K.HasVal A a) : ∀ᵍ x, rk (a x) = rk A := by filter_upwards [h, K.rk_val A] with x e r using e ▸ r
theorem dist_eq (h : K.HasVal A a) (h' : K.HasVal B b) : ∀ᵍ x, dist (a x) (b x) = dist A B := by
  filter_upwards [h, h', K.dist_val A B] with x e e' r using e ▸ e' ▸ r
theorem le_iff (h : K.HasVal A a) (h' : K.HasVal B b) : A ≤ B ↔ ∀ᵍ x, a x ≤ b x :=
  K.le_iff.trans (eventually_congr (by filter_upwards [h, h']; simp +contextual))
theorem eq_iff (h : K.HasVal A a) (h' : K.HasVal B b) : A = B ↔ ∀ᵍ x, a x = b x :=
  K.eq_iff.trans (eventually_congr (by filter_upwards [h, h']; simp +contextual))

theorem rk_of_frequently (h : K.HasVal A a) {p : ℝ → Prop} (f : ∃ᶠ x in cocountable, p (rk (a x))) : p (rk A) :=
  let ⟨_, m, e⟩ := (f.and_eventually h.rk_eq).exists; e ▸ m

end HasVal

variable {A B : K.Sub ι}

end FunctionField
end GaussianFoundations.Existence
