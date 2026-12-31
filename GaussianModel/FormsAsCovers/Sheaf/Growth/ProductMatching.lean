import GaussianModel.FormsAsCovers.Sheaf.Growth.RayPowers
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Growth
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Main
import GaussianModel.FormsAsCovers.Sheaf.GenericFibre.Defs

noncomputable section
namespace FormsAsCovers.Sheaf.Growth

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Pigeon
open Submodule (span subset_span span_le)
open UltraPower (diag)
open scoped Pointwise Grand.Volume

section

variable {K F G E β : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype β] {S N P W M W' M' : Set F} {Λ δ δ' : ℝ}
  {Y : Pads K E} {D : Val E → ℝ}

theorem exists_both (a b : F) : ∃ y, y ∣ a ∧ y ∣ b ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ := (exists_gcd a b).imp fun _ h => ⟨Dvd.intro _ h.1, Dvd.intro _ h.2.1, h.2.2⟩

def Moved (g : 𝔖) (δ : ℝ) (W M : Set F) : Prop := ∃ τ y : F, 1 - ‖τ‖ ≤ δ ∧ ‖y‖ ≤ δ ∧ ∀ s ∈ W, ∃ β ∈ M, y ∣ ev s * od τ - g • β

theorem Moved.image (φ : F →ₒ G) : Moved 1 δ W M → Moved 1 δ (φ '' W) (φ '' M)
  | ⟨τ, y, a, b, h⟩ => ⟨φ τ, φ y, by rwa [φ.rank_map], by simpa, forall_mem_image.2 fun s m => have ⟨β, m, k⟩ := h s m; ⟨_, ⟨β, m, rfl⟩, by simpa using map_dvd φ k⟩⟩

theorem Moved.near [Serves K F] {γ g R Z ε ε' η T z₀ m σ} {d : β → Polynomial F} {Λ : Bool → K} (h : Moved γ δ W M) (f : W.Finite)
    (near : Near (.id _) R Z ε η T z₀ (fun i => (d i).map (moveHom g)) (emb K F ∘ Λ) σ) (ok : ∀ b, (σ b).natDegree ≤ m ∧ ∀ k, (σ b).coeff k ∈ span Kᵐᵒᵖ (od '' W))
    (l : ε + 2 * ((Fintype.card β + 1) * δ) ≤ ε') : ∃ (Λ : Bool → K) (θ : K) (c : Bool × Fin (m + 1) → F), (∀ j, c j ∈ span Kᵐᵒᵖ M) ∧
      Near (.id _) R Z ε' η T z₀ d (emb K F ∘ Λ) fun b => poly fun k => emb K F θ * c (b, k) := by
  obtain ⟨τ, y, a, b, k⟩ := h
  obtain ⟨g₀, e₀⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd f.countable
  obtain ⟨g₁, e₁⟩ := exists_move_on g (countable_range fun p : β × ℕ => (d p.1).coeff p.2)
  obtain ⟨g₂, e₂⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even (countable_range fun p : β × ℕ => g₀⁻¹ • g₁ • (d p.1).coeff p.2)
  let act := MulSemiringAction.toRingHom 𝔖 F
  have this (j : Bool × ℕ) : ∃ c ∈ span Kᵐᵒᵖ M, y ∣ ev (g₀⁻¹ • (σ j.1).coeff j.2) * od τ - γ • c := by
    obtain ⟨v, m, w, k, e⟩ := Submodule.mem_sup.1 <| ev_mul_mem (v := τ) (Y := span _ ((γ • ·) '' M) ⊔ ideal K y) (by
      rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
      obtain ⟨β, o, k⟩ := k s m
      exact Submodule.mem_sup.2 ⟨_, subset_span ⟨β, o, rfl⟩, _, k, by simp [show od s = _ from e₀ s m]⟩) (copy_mem_span g₀⁻¹ ((ok j.1).2 j.2))
    exact ⟨γ⁻¹ • v, by simpa [-image_smul, image_image] using copy_mem_span γ⁻¹ m, by simpa [← e] using k⟩
  choose c mem dvd using this
  obtain ⟨π, onto⟩ := exists_surjective_nat (Bool × ℕ)
  obtain ⟨_, ⟨θ, rfl⟩, -, conj⟩ := Serves.out (K := K) ((g₂ * g₀⁻¹ * g₁)⁻¹ * γ) ∅ (c ∘ π) countable_empty nofun
  refine ⟨fun b => (g₂ * g₀⁻¹ * g₁)⁻¹ • ev (g₀⁻¹ • Λ b), θ, _, fun j => Submodule.smul_mem _ (MulOpposite.op θ⁻¹.1) (mem (j.1, j.2)), ?_⟩
  convert (((near.map (act g₀⁻¹)).map ev).move (τ := od τ) (σ' := fun b => poly fun j : Fin (m + 1) => γ • c (b, j)) (by rwa [norm_hom]) b (fun b j => ?_) l).map
    (act (g₂ * g₀⁻¹ * g₁)⁻¹) using 2 with i b
  · ext j
    simp [act, show moveHom g _ = _ from e₁ _ ⟨(i, j), rfl⟩, show ev _ = _ from e₂ _ ⟨(i, j), rfl⟩, mul_smul]
  · simp [act]
  · rename_i b
    rw [map_poly]; congr 1; funext k
    obtain ⟨n, e⟩ := onto (b, k)
    have : emb K F θ * c (π n) = _ • c (π n) * emb K F θ := conj n
    rw [e] at this
    rw [smul_eq, ← mul_assoc, this, mul_assoc, ← map_mul]; simp [act, mul_smul]
  rw [coeff_poly, Polynomial.coeff_map, Polynomial.coeff_map]
  split_ifs
  exacts [dvd (b, j), by simp [Polynomial.coeff_eq_zero_of_natDegree_lt ((ok b).1.trans_lt (show m < j by omega))]]

end

variable {K k EB EY EX : Type} [OpField K] [OpField k] [Consts K k] [AddCommGroup EB] [Module ℚ EB] [AddCommGroup EY] [Module ℚ EY]
  [AddCommGroup EX] [Module ℚ EX] {dB dY dX : ℕ} {B : Variety K EB dB} {Y : Variety k EY dY} {X : Variety K EX dX} (T : Same.TotalSpaceStructure B Y X) {Λ δ ε : ℝ}

def sums (V : Set Y.F) (D : Val EB → ℝ) : AddSubgroup X.Lim := .closure (image2 (T.onX · * T.up ·) V (B.𝒜 D))

structure Fixed where
  j : k →ₒ B.F
  i : Y.F →ₒ X.F
  u : B.F →ₒ X.F
  onX (s) : T.onX s = diag late (i s)
  up : T.up = UltraPower.map late u
  square (c) : i (emb k _ c) = u (j c)
  const (a) : u (emb K _ a) = emb K _ a
  left (C : Finset k) {θ : ℝ} : 0 < θ → ∃ D, IsPolytope D ∧ ∃ σ, ∀ c ∈ C, ∃ β ∈ B.𝒜 D, ‖diag late (j c) - σ * β‖ ≤ θ

end FormsAsCovers.Sheaf.Growth
