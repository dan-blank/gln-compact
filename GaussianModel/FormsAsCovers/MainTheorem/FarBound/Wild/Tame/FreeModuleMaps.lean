import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.RingTranslation
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.ApproximateSectionCommutation

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near
open GaussianFoundations.TestsBoundedBy (spare)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} {R : Matrices Y.all 𝕋.base.C n}
  {a b h u o : Deg H} {r η ρ : ℝ} {pos : 0 < r} {σ : I → Y.Fn} {U : P → ℝ}

local instance (Q q) : Fintype (pad Y Q q) := (Free.finite_pad ..).fintype

structure Terms (σ : I → Y.Fn) (U : P → ℝ) (g : Deg H) where
  Q : ∀ n, Val (X.E n) → ℝ
  y : I → Y.Fn
  β (q : I) : pad Y Q q → Y.Ring
  near : X.Near U Q
  null : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0)
  spec (q a) : β q a ∈ Y.all.sec g ∧ Lies (range TestsBoundedBy.odd) (β q a) ∧ od (y q) ∣ od (σ q) * od a.1 - Y.fn (β q a)

namespace Terms
variable (T : Terms σ U (b - h))

abbrev col (t : Seed R h pos) (q a) := R.act h b (T.β q a) *ᵥ t.ξ q

variable {t : Seed R h pos} (fresh : ∀ q a, t.Fresh q b (T.β q a))
include fresh

theorem comb_mem (k : ∀ q, pad Y T.Q q → 𝕋.base.C) :
    (vec _ pos fun q => Free.comb (fun a : pad Y T.Q q => ev (od (𝕋.change.hom a))) (k q), fun i => lim fun q => Free.comb (T.col t q) (k q) i) ∈ t.rel σ b := by
  refine ⟨U, T.Q, _, T.near, fun q => (EvenSiteBaseChange.span_pad T.Q q).ge ⟨k q, rfl⟩, rfl, _,
    fun q => sum_mem (t := .univ) fun a _ => Submodule.smul_mem _ (op (k q a)) (Submodule.subset_span ⟨⟨_, (T.spec q a).1⟩, fresh q a, rfl⟩),
    fun ε p => (T.null.eventually_le_const p).mono fun q l => ⟨_, l, ?_⟩, by simp only [Prod.snd_sum]; rfl⟩
  simp only [Prod.fst_sum, Free.comb_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ => ?_
  simpa only [map_sub, map_mul, map_oddEmbedding, sub_mul, mul_assoc] using! (map_dvd ev (map_dvd 𝕋.change.hom (T.spec q a).2.2)).mul_right (emb _ _ (k q a))

theorem total (v) (m : v ∈ rows 𝕋.base pos U) : ∃ w, (v, w) ∈ t.rel σ b := by
  obtain ⟨z, i, rfl⟩ := (Free.rows_eq T.near).le m
  choose k e using fun q => (EvenSiteBaseChange.span_pad (𝕋 := 𝕋) T.Q q).le (i q)
  obtain rfl : _ = z := funext e
  exact ⟨_, T.comb_mem fresh k⟩

theorem large {x} (l : ∀ᶠ q in tripleUltrafilter, x ≤ extent (T.col t q)) : ∃ w : Fin (n b) → _, x ≤ extent w ∧ ∀ j, ∃ v ∈ rows 𝕋.base pos U, (v, w j) ∈ t.rel σ b := by
  choose W img using fun q => Mx.exists_eq_img (Submodule.fg_span (R := 𝕋.base.Cᵐᵒᵖ) (finite_range (T.col t q)))
  refine ⟨fun j i => limitMatrix₂ W i j, extent_eq (fun j i => limitMatrix₂ W i j) ▸ ge_of_tendsto (tendsto_rank_limitMatrix W) (l.mono fun q l => by rwa [extent, img] at l), fun j => ?_⟩
  choose k e using fun q => (Free.range_comb _).ge ((img q).ge ⟨Pi.single j 1, mulVec_single_one (W q) j⟩)
  exact ⟨_, (Free.rows_eq T.near).ge ⟨_, fun q => (EvenSiteBaseChange.span_pad T.Q q).ge ⟨k q, rfl⟩, rfl⟩, by simpa only [e] using! T.comb_mem fresh k⟩

end Terms

variable (R pos h u o) in
structure Maps (𝒞 : Set (Deg H)) (η : ℝ) where
  t : Seed R h pos
  σ : I → Y.Fn
  φ (c : Deg H) : rows 𝕋.base pos ↑(c + u) →ₗ[𝕋.base.flat.Cᵐᵒᵖ] Fin (n (c + o)) → 𝕋.base.flat.C
  mem {c : Deg H} : c ∈ 𝒞 → ∀ v, (v.1, φ c v) ∈ t.rel σ (c + o)
  large : ∃ w : Fin (n (0 + o)) → _, Mx.rk (R.act (0 + o) (0 + o) 1) - η ≤ extent w ∧ ∀ j, ∃ v ∈ rows 𝕋.base pos ↑(0 + u), (v, w j) ∈ t.rel σ (0 + o)

end FormsAsCovers.Summit.Far.Tame
