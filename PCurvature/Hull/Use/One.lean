import PCurvature.Hull.Use.Calculus
import PCurvature.Hull.Use.Orthogonal

noncomputable section
namespace PCurvatureTheory.Hull
open Filter NumberField Module Real Submodule
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {T m σ κ Λ : Type} {𝓢 : Scale T} {ι : F →+* ℂ} [Fintype m] [Fintype σ] [DecidableEq σ] [Fintype κ] [Fintype Λ]
  {a a' ε L : ℝ} {N : ℕ}

theorem hull_le_hull {S S' : Set (κ → ℂ)} (le : a ≤ a') (h : ∀ x ∈ S, Combo S' (exp ((a' - a) * N)) x) : hull ι (conv S) L a N ≤ hull ι (conv S') L a' N := by
  refine span_mono fun v ⟨low, b, hb, near⟩ => ⟨fun k => (low k).imp_right (·.trans (by gcongr)), _,
    Combo.shrink (by simpa using Combo.trans hb h (exp_nonneg _)), le_of_eq_of_le ?_ (near.trans (by gcongr))⟩
  rw [Complex.coe_smul, smul_smul, ← exp_add]; ring_nf

theorem hull_conv_mono (S : Set (κ → ℂ)) (le : a ≤ a') : hull ι (conv S) L a N ≤ hull ι (conv S) L a' N :=
  hull_le_hull le fun _ h => (Combo.mem h).mono (one_le_exp (by bound))

section
variable {S S' : T → Set (m → MvPolynomial σ ℂ)}

theorem Within.hull_le (h : Within 𝓢 S S') (ι : F →+* ℂ) (w L) (lt : a < a') :
    ∀ᶠ t in 𝓢.filter, hullOf ι (S t) w L a (𝓢.N t) ≤ hullOf ι (S' t) w L a' (𝓢.N t) :=
  (h _ (sub_pos.2 lt)).mono fun _ h => hull_le_hull lt.le (Set.forall_mem_image.2 fun x hx => (h x hx).map _)

omit [Fintype m] [DecidableEq σ] in
theorem IsBox.exists_box (h : IsBox 𝓢 S) : ∃ (B : Box m σ) (A : B.I → B.J → 𝓢.coeffs), ∀ᶠ t in 𝓢.filter, ∀ W,
    B.body (fun i j => (A i j).1 t) W (𝓢.N t) = jet W '' S t ∧ conv (jet W '' S t) = jet W '' S t := by
  have convex := h.convex
  obtain ⟨J, _, out, d, K, ⟨I, _, A, c, r, b, hr, hK⟩, ⟨C, hM⟩, h⟩ := h
  refine ⟨⟨I, J, out, d, (exp C).toNNReal, c, r, hr, b⟩, A, ?_⟩
  filter_upwards [hK, hM, h, convex] with t hK hM h convex W
  refine ⟨?_, by rw [conv_image, convex]⟩
  rw [h]
  refine Set.ext fun x => ⟨fun ⟨f, deg, _, le, e⟩ => ⟨_, ⟨f, ⟨deg, (hK f).2 le⟩, rfl⟩, funext fun k => (e k.1 k.2).symm⟩, ?_⟩
  rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  exact ⟨f, hf.1, by simpa [exp_nonneg, ← exp_nat_mul, mul_comm C] using hM f hf, (hK f).1 hf.2, fun _ _ => rfl⟩

end

omit [NumberField F] in
theorem Near.lose {S S' : Set (κ → ℂ)} {Z} {R R' d : ℝ} (h : Near ι S Z (exp (-R * N)) d) (h' : ∀ x ∈ S', Combo S (exp ((R - R') * N)) x) :
    Near ι S' Z (exp (-R' * N)) d := by
  convert h.combo (exp_nonneg _) h' using 1
  rw [← exp_add]; ring_nf

def Use.term (W : ℕ) (l : Λ) : (Λ × m → MvPolynomial σ ℂ) →ₗ[ℂ] Jet m σ W ℂ := jet W ∘ₗ .funLeft ℂ _ (l, ·)

open Use

variable [IsGalois ℚ F] (K : TheoremK) (hι : ¬ComplexEmbedding.IsReal ι) [Nonempty σ] {𝒰 : Ultrafilter ℕ}
include K hι

theorem Boxed.part_one {top : (𝒰 : Filter ℕ) ≤ atTop} {S : ℕ → Set (m → MvPolynomial σ ℂ)} {S' : ℕ → Set (Λ × m → MvPolynomial σ ℂ)}
    (hS : Boxed (.small ι top) S) (hS' : Boxed (.small ι top) S') {c : Λ → ℕ → ℂ} (hc : Orthogonal 𝒰 ι c) {w : ℕ} {L R R' : ℝ} (ha : a < a') (hR : R' < R)
    (h : ∀ δ > 0, ∀ᶠ N : ℕ in 𝒰, Near ι ((fun f => ∑ l, c l N • jet (w * N) fun μ => f (l, μ)) '' S' N) (hullOf ι (S N) w L a N)
      (exp (-R * N)) (δ * N ^ card σ)) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in 𝒰, Near ι (⋃ l, (fun f => c l N • jet (w * N) fun μ => f (l, μ)) '' S' N) (hullOf ι (S N) w L a' N) (exp (-R' * N)) (ε * N ^ card σ) := by
  obtain ⟨P, hP, le, ge⟩ := hS
  obtain ⟨P', hP', le', ge'⟩ := hS'
  obtain ⟨B, A, e⟩ := hP.exists_box
  obtain ⟨B', A', e'⟩ := hP'.exists_box
  have (x : (Scale.small ι top).coeffs) : ∃ y, Small 𝒰 y ∧ ∀ N, ι (y N) = x.1 N := x.2.imp fun _ => .imp_right congrFun
  choose y small hy using this
  obtain ⟨a₁, h₁, ha⟩ := exists_between ha
  obtain ⟨a₂, h₂, ha⟩ := exists_between ha
  obtain ⟨R₂, l₂, hR⟩ := exists_between hR
  obtain ⟨R₁, l₁, hR⟩ := exists_between hR
  obtain ⟨δ, hδ, H⟩ := (K F ι hι m σ).1 𝒰 top Λ c hc ε hε
  have H := H B (fun N i j => y (A i j) N) (fun _ _ => small _) B' (fun N i j => y (A' i j) N) (fun _ _ => small _) w L a₁ a₂ R₁ R₂ h₂ l₁
  simp only [Box.hull, hy] at H
  specialize H <| by
    filter_upwards [h δ hδ, e, e', le.hull_le ι w L h₁, ge' _ (sub_pos.2 hR)] with N h e e' le ge'
    rw [(e _).1, (e' _).1, ← (e _).2]
    refine (h.mono le_rfl le le_rfl le_rfl).lose ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    simpa only [LinearMap.sum_apply] using! (ge' f hf).map (∑ l, c l N • term (w * N) l)
  filter_upwards [H, e, e', ge.hull_le ι w L ha, le' _ (sub_pos.2 l₂)] with N h e e' ge le'
  rw [(e _).1, (e' _).1, ← (e _).2] at h
  refine (h.mono le_rfl ge le_rfl le_rfl).lose ?_
  rintro _ ⟨_, ⟨l, rfl⟩, f, hf, rfl⟩
  exact ((le' f hf).map (c l N • term (w * N) l)).subset (Set.image_subset_iff.2 fun g hg => ⟨_, ⟨g, hg, rfl⟩, l, rfl⟩)

end PCurvatureTheory.Hull
