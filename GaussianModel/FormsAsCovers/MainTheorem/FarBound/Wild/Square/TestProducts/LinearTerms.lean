import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.Main
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.PresentationComparison
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.GenericFibreSheaves

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Topology Diagonal
open Set hiding seq
open Filter hiding seq
open Grand.Variety (emb ev od late exists_dvd_all)
open FormsAsCovers.Blur.ModuleRanks (Setup sections)
open Robustness.Bridge (Widths lies_image)
open Robustness.Bridge.Terms (seq good)
open scoped ENNReal Pointwise

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem exists_divisors {F J : Type} [OpField F] [Fintype J] {y : UltraPower F late} {z : J → ℕ → F} (h : ∀ j, y ∣ .mk late (z j)) {ε : ℝ} (l : ‖y‖ < ε) :
    ∃ w : ℕ → F, (∀ j n, w n ∣ z j n) ∧ ∀ᶠ n in late, ‖w n‖ ≤ ε := by
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
  choose t e using fun j => (UltraPower.mk_surjective late).exists.1 (h j)
  let rest (j : Option J) := j.elim y fun j => z j - y * t j
  choose w dvd small using fun n => exists_dvd_all .univ (rest · n)
  refine ⟨w, fun j n => by simpa [rest] using (dvd n (some j) (by simp)).add ((dvd n none (by simp)).mul_right (t j n)),
    ((tendsto_finsetSum .univ fun j _ => UltraPower.tendsto_rank late (rest j)).eventually_le_const (u := ε) ?_).mono (small · |>.trans)⟩
  simpa [rest, Fintype.sum_option, e]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {P P' I : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {c : Setup L n} [Variety.Consts (Op (Blur.True.ground c.𝓖).k.lin) X'.self.Fn] {flag : Bool} {Z : Widths X' flag} {Q : ℕ → P' → ℝ} {f : c.M.X.F →ₒ X'.self.Fn}

local notation "𝕊" => Op (Sht (matrices L) n)
local notation "𝔽" => X'.self.Fn
local notation "𝐥" => Robustness.Bridge.Terms.lim f

theorem exists_terms_off (h : Z.Holds f c.M.X.tower Q) {e σ} {T : Set Site} (m : σ ∈ (sections c.R).sec e) (off : Lies Tᶜ σ) (count : T.Countable) :
    ∃ s ∈ (good Z Q f).sec e, 𝐥 s = σ ∧ Lies Tᶜ (seq f s) := by
  obtain ⟨s, k, rfl⟩ := h.exists_good m
  obtain ⟨⟨V, sub, cV, on⟩, A, -, cA, all⟩ := And.intro off.exists_countable (lies_pi.2 fun j => OpField.lies (seq f s j)).exists_countable
  obtain ⟨g, fix, away⟩ := exists_away (T := A \ V) (cA.mono sdiff_le) cV count fun _ => And.right
  have same (a : 𝔽) : QuaternionForms.move g.toEmbedding a = g • a := QuaternionForms.move_eq _ (OpField.lies a) fun _ _ => rfl
  refine ⟨⟨(g • seq f s, 𝐥 s), (UltraPower.smul_mk ..).symm.trans ((congrArg (g • ·) (Robustness.Bridge.Terms.mk_seq f s)).trans ((map_smul ..).symm.trans (congrArg _ (on.fixed fix))))⟩,
    ⟨m, fun _ _ _ _ _ _ _ _ _ _ _ L t => by simpa only [RingHom.comp_apply, QuaternionForms.moveHom_apply, same] using! k.2 (L.move g.toEmbedding) t⟩, rfl,
    (lies_image g all).mono (image_subset_iff (t := Tᶜ) |>.2 fun s m => (em (s ∈ V)).elim (fun i => mem_of_eq_of_mem (s := Tᶜ) (fix s i) (sub i)) fun i => away ⟨s, ⟨m, i⟩, rfl⟩)⟩

def letter (D : ℚ) (a : 𝕊) : c.M.X.F := c.M.x (D • c.γ 0) * emb 𝕊 c.M.X.F a

variable (Z Q f) (g : c.𝔾) (l : Filter I) {A : I → Native X} (φ : ∀ i, X'.self.Fn × X'.self.Fn →+* Module.End (A i).R (A i).N) (term : I → ℕ) (δ : ℝ≥0∞) (D : ℚ)

def Ratios (U W : ∀ i, (A i).Sub) : Prop := ∀ᶠ e : ℚ in 𝓝[>] 0, ∀ a : 𝕊, ∀ s ∈ (good Z Q f).sec e, ∀ s' ∈ (good Z Q f).sec e, ∀ r ∈ (good Z Q f).sec (D + e),
  ∀ r' ∈ (good Z Q f).sec (D + e), ‖Robustness.origin c D * fam c a * 𝐥 s - 𝐥 r‖ ≤ e → IsUnit (𝐥 s) → Commute (𝐥 s) (fam c a) →
    𝐥 s' = .map late (c.M.acts.hom g) (𝐥 s) → 𝐥 r' = .map late (c.M.acts.hom g) (𝐥 r) → ∀ᶠ i in l, letI x := (f (c.M.acts.hom g (letter D a)), f (letter D a))
      𝔤 ((U i).map (φ i x)) (W i ⊔ (φ i (x * (seq f s' (term i), seq f s (term i)) - (seq f r' (term i), seq f r (term i)))).range) ≤ δ

abbrev centred (U : ∀ i, (A i).Sub) (i : I) : (A i).Sub := (U i).map (φ i (f (c.M.acts.hom g (letter (-D) 1)), f (letter (-D) 1)))

variable {Z Q f g l φ term δ}

end FormsAsCovers.Summit.Far.Halves.Kept
