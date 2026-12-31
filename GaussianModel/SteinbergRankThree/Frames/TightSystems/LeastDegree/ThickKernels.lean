import GaussianModel.SteinbergRankThree.Frames.JetShadows.Basic
import GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import GaussianModel.SteinbergRankThree.Surface.Polarisation

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {I : Type} [Finite I] {T : Frame Ω G P} {E β : Profile G} {M N A C K Q X Z : Ω.Sub Unit} {f : Ω.Map Unit Unit} {δ η τ : ℝ}

namespace Filling

theorem acts_inf_le (e : S.IsCell E) (a : v.field A) (q : v.const Q) (X) : v.acts E (X ⊓ Q) (A ⊓ Q) ≤ v.acts E X A := by
  have b := v.const_le q
  linarith [v.acts_sup_add_inf e a b X Q, v.acts_const_left e b q, excess_self₃ Q, v.acts_nonneg E (X ⊔ Q) (A ⊔ Q)]

variable (v) in
def Detects (E : Profile G) (τ η : ℝ) (M C K : Ω.Sub Unit) : Prop := ∃ X Z, X ≤ K ∧ K ≤ Z ∧ Z ≤ M ∧ rk Z ≤ rk X + η ∧
  v.acts E X C ≤ 0 ∧ ∀ Y ≤ M, 2 * τ * exc Y Z ≤ v.acts E Y C

theorem Detects.dist_le (h : Detects v E τ η M C K) (e : S.IsCell E) (t : τ ∈ Set.Ioo 0 1) (m : v.const M) (n : v.const N) (c : v.field C)
    (a : v.field A) (g : v.const f.graph) (l : A ≤ N) (into : f.image M ≤ N) (d : dist C (M ⊓ f.preimage A) ≤ τ * η)
    (ker : rk (M ⊓ f.ker) ≤ η) (size : rk N ≤ rk M + η) : dist (f.image K) (v.shade E τ A) ≤ 13 * η := by
  obtain ⟨X, Z, lo, hi, top, gap, zero, dear⟩ := h
  have a' : v.field (f.preimage A) := Class.relPreimage _ (v.const_le g) a
  have h₁ : v.acts E (f.image X) A ≤ τ * η := by
    grw [← v.acts_preimage e a g, v.acts_le_add e a' c X X, zero, ← d, ← excess_le_dist₂, excess_self₃, zero_add, zero_add]
    exact excess_mono₃ le_rfl inf_le_right
  have h₂ := le_of_mul_le_mul_left ((v.mul_excess_shade_le₂ e a τ _).trans h₁) t.1
  have h₃ := v.shade_max e a τ (f.image X)
  have sub := v.shade_le_const e a n l t.2
  generalize v.shade E τ A = B at *
  have h₄ : 2 * τ * exc (M ⊓ f.preimage B) Z ≤ v.acts E B A + τ * η := by
    grw [dear _ inf_le_left, v.acts_le_add e c (v.field.inf (v.const_le m) a') _ (M ⊓ f.preimage B), excess_self₃, zero_add, excess_le_dist₂, dist_comm, d,
      inf_comm M, inf_comm M, acts_inf_le e a' m, v.acts_preimage e a g, v.acts_mono e a a (f.gc.l_u_le B) le_rfl]
  have h₅ : 2 * exc (M ⊓ f.preimage B) Z ≤ rk B - rk (f.image X) + 2 * η := le_of_mul_le_mul_left (by linarith) t.1
  have h₆ := f.rk_image_le (M ⊓ f.preimage B)
  rw [f.image_inf_preimage] at h₆
  linarith [dist_triangle_left (f.image K) B (f.image X), f.dist_image_le X K, dist_of_le lo, rk_mono hi, dist_eq_two_mul_excess (f.image X) B,
    rk_sup_add_inf (f.image M) B, rk_mono (sup_le into sub), f.rk_exact M, f.rk_exact X, rk_le_rk_add_excess (M ⊓ f.preimage B) Z,
    rk_mono (inf_le_inf_right f.ker (lo.trans (hi.trans top)))]

theorem thin_detects (m : T ∈ v.frames) (f : S.Fits T E) (z : E ≠ 0) (p : 0 < η) : ∀ᶠ β : Profile G in thin G, ∀ Q, v.const Q → On T.sitesᶜ Q →
    Detects v E (β.area / (2 * E.area)) (T.unit * η * rk Q) (T.space ⊓ Q) (T.K v.pt β ⊓ Q) (T.K v.pt E ⊓ Q) := by
  obtain ⟨δ, d, lo⟩ := E.exists_lower_area (half_pos p)
  obtain ⟨E', i', -, -, hi⟩ := E.exists_outside univ_mem (half_pos p)
  have i := E.inside_lower d
  have e := f.isCell z
  filter_upwards [S.thin_fits f.mem, i'.margin_left, tendsto_star_thin.eventually ((S.thin_fits f.mem).and i.margin_left)] with β b out ⟨b', inn⟩ Q q o
  have k := v.field_K m β
  refine ⟨T.K v.pt E' ⊓ Q, T.K v.pt (E.lower δ) ⊓ Q, inf_le_inf_right _ (T.K_anti _ i'.le), inf_le_inf_right _ (T.K_anti _ i.le),
    inf_le_inf_right _ (T.K_le ..), ?_, (acts_inf_le e k q _).trans (v.acts_K_eq_zero e m b out).le, fun Y y => ?_⟩
  · have r (ψ) : rk (T.K v.pt ψ ⊓ Q) = rk (T.K v.pt ψ) * rk Q := Indep.rk_inf (by have := T.on_K v.pt ψ; sites)
    rw [r, r, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (rk_nonneg _)
    nlinarith [T.exc_le v.pt (i.le.trans i'.le), rk_le_rk_add_excess (T.K v.pt (E.lower δ)) (T.K v.pt E'), T.unit_pos]
  · have h := v.le_acts_K (Y := Y) e m (f.lower δ) b b' inn (by simpa using y.trans inf_le_left)
    have := e.pos
    rw [pow_unit, pow_unit] at h
    grw [Jets.excess_inf_of_le₈ (y.trans inf_le_right), ← v.acts_mono e k (v.field.inf k (v.const_le q)) le_rfl inf_le_left]
    linear_combination (norm := (apply le_of_eq; field)) h / E.area

omit [IsRich Ω] in
theorem nearIso_of_map {k : SubField Ω} {X X' : I → Ω.Sub Unit} {Q' : Ω.Sub Unit} {R : Set Site} (r : k.Rich) (c : k M ∧ k N ∧ k Q ∧ k Q') (g : k f.graph)
    (m : On R M) (n : On R N) (q : On Rᶜ Q) (q' : On Rᶜ Q') (x : ∀ i, X i ≤ M ∧ On R (X i) ∧ old k (X i))
    (x' : ∀ i, X' i ≤ N ∧ On R (X' i) ∧ old k (X' i)) (z : M ⊓ Q ≠ ⊥) (z' : N ⊓ Q' ≠ ⊥) (p : 0 < δ)
    (size : |rk (M ⊓ Q) - rk (N ⊓ Q')| ≤ δ * rk (M ⊓ Q)) (top : dist (f.image (M ⊓ Q)) (N ⊓ Q') ≤ δ * rk (M ⊓ Q))
    (h : ∀ i, dist (f.image (X i ⊓ Q)) (X' i ⊓ Q') ≤ δ * rk (M ⊓ Q)) : NearIso k (100 * δ) M X N X' := by
  have all {M Q : Ω.Sub Unit} {X : I → Ω.Sub Unit} (c : k M) (m : On R M) (q : On Rᶜ Q) (x : ∀ i, X i ≤ M ∧ On R (X i) ∧ old k (X i)) :
      ∀ j, let Y := Option.elim' ⊥ (Option.elim' M X) j; Y ≤ M ∧ Indep Y Q ∧ old k Y
    | none => ⟨bot_le, show Indep ⊥ Q by sites, Class.bot _⟩
    | some none => ⟨le_rfl, show Indep M Q by sites, Nullstellensatz.Constants.le_baseConstantPart c⟩
    | some (some i) => let ⟨l, o, a⟩ := x i; ⟨l, show Indep (X i) Q by sites, a⟩
  refine (NearIso.of_sends (X := Option.elim' ⊥ (Option.elim' M X)) (X' := Option.elim' ⊥ (Option.elim' N X')) r none (some none) ⟨_, g, ?_⟩ c
    (all c.1 m q x) (all c.2.1 n q' x') ⟨rfl, rfl⟩ z z' p size).comp fun i => some (some i)
  rintro (_ | _ | i)
  · exact le_trans (show dist (f.image (⊥ ⊓ Q)) (⊥ ⊓ Q') ≤ _ by simp) top
  · exact top
  · exact h i

end Filling
open Filling

end SteinbergRankThree.Surface.Var
