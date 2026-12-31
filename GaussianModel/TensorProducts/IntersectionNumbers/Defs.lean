import GaussianModel.TensorProducts.IntersectionNumbers.CuspidalTests

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset

variable {I P ι : Type} {n N : I → ℕ} [Fintype I] [Setting I n P] {R α t c : ι → ℝ} {𝒯 : Theory R P} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {X : ι → Loc P} {a : ι → ℝ → ℝ} {B B' W W' V : ι → P → ℝ} {y y' : ι → Cls P}

variable (𝒯 F ρ) in
def Applies (α : ι → ℝ) (a : ι → ℝ → ℝ) (B W : ι → P → ℝ) (y : ι → Cls P) : Prop :=
  ∃ X, 𝒯.full.IsProduct F ρ α X ∧ Evals R 𝒯.good B (fun i => shaped ρ (α i) (a i) (X i)) W y

theorem label_mul_shaped (g : ℝ → ℝ) (α a) (X : Loc P) : lab (fun p => g (spot α p)) * shaped ρ α a X = shaped ρ α (fun σ => g σ * a σ) X := by
  have : profile (P := P) α (fun σ => g σ * a σ) = fun p => g (spot α p) * profile α a p := by ext; simp [profile]; ring
  rw [shaped, shaped, this, label_mul₃]; ring

namespace Applies

variable (h : Applies 𝒯 F ρ α a B W y)
include h

theorem bdd : Bdd R y := h.choose_spec.2.bdd

theorem comp {κ : Type} (e : κ → ι) :
    Applies (𝒯.comp e) F ρ (fun k => α (e k)) (fun k => a (e k)) (fun k => B (e k)) (fun k => W (e k)) fun k => y (e k) := let ⟨_, x, k⟩ := h; ⟨_, x.comp e, k.comp e⟩

theorem mono (l : GaussianTensorProducts.Under R B B') : Applies 𝒯 F ρ α a B' W y := h.imp fun _ => .imp_right (·.mono l)

theorem congr (e : ∀ i, ∀ p ∈ 𝒯.good i, W i p = W' i p) (k : ∀ i, y i = y' i) : Applies 𝒯 F ρ α a B W' y' := h.imp fun _ => .imp_right (·.congr (fun _ => rfl) e k)

theorem const_mul (b : Bounded R c) : Applies 𝒯 F ρ α a B (fun i p => c i * W i p) fun i => (c i : ℂ) • y i := h.imp fun _ => .imp_right (·.const_mul b)

end Applies

variable [Nonempty I]

theorem Applies.evals (h : Applies 𝒯 F ρ α a B W y) (f : Forms N 𝒯 F A ρ v) (s : Shape R (ρ / 2) α a) (g : 𝒯.full.Good W) (x : 𝒯.full.IsProduct F ρ α X) :
    Evals R 𝒯.good B (fun i => shaped ρ (α i) (a i) (X i)) W y :=
  let ⟨_, x', e⟩ := h
  have t := f.placed s.bounded x
  Evals.null (𝒯 := 𝒯.full) e (slim_abs_of_good g) ((((x'.unique x).mul_left (t.profile s).isTest.tame).mul_left (.cut (slim_abs_of_good g))).congr fun i => by unfold shaped; ring)
    (.of_le_mul (.const 1) (by simp)) (t.shaped s).supportedTest.tame.step

end GaussianTensorProducts.Number
