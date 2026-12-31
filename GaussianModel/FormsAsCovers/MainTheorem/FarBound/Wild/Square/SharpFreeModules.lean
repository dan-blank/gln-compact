import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.RegularFreeModules

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Half

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Model.Over Diagonal
open FormsAsCovers.Blur.True (Tower Polarised Close)
open Grand.Variety (emb Consts late ev od excess tens ideal)
open Submodule (span subset_span)
open QuaternionForms (Rk)
open scoped ENNReal Pointwise
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Filter Topology Model.Over
open FormsAsCovers.Blur.True (Polarised)
open Grand.Variety (excess)
open scoped ENNReal
open Robustness.Bridge

variable {P P' K I : Type} [Divisors P] [Divisors P'] [OpField K] {d d' e : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} {h : Half X X' π}
  {Y : Polarised K Unit e} {Q : ℕ → P → ℝ} {far : Bool} (H : h.AveragingModelData Y Q far) {ε : ℝ}

local notation "𝔽" => X'.self.Fn

variable (h) in
abbrev pad (b i : ℕ) : Set X'.F := h.B.pad b i

namespace AveragingModelData

def inside : Inside h.B Y :=
  have lift := open QuaternionForms Grand Grand.Variety Diagonal in exists_lift (emb h.B.Ω (moved X X' h.change).F) (H.hom.comp (emb K Y.F)) H.lower
  ⟨H.hom, lift.choose, H.small, (lift.choose_spec · |>.symm),
    fun c => (emb h.B.Ω (moved X X' h.change).F).injective ((lift.choose_spec _).trans ((H.const c).trans (h.B.tower c).symm)), H.hull⟩

theorem exists_trim {Q : ℕ → P' → ℝ} (mono : Monotone Q) : ∃ W : ℕ × ℕ → Finset 𝔽, ∀ ε > 0, ∀ᶠ a in Robustness.Bridge.wide,
    H.Z.Exact Q ε 0 (W a) ∧ Among ε (W a) (X'.self.embed '' h.pad (a.1 + 1) a.2) ∧ Among ε (X'.self.embed '' h.pad (a.1 + 1) a.2) (W a) := by
  have ex (b : ℕ) := exists_diagonal (l := late) (W := fun _ => Finset 𝔽) (ι := Set.Ioi (0 : ℚ)) (tendsto_id'.2 Nat.hyperfilter_le_atTop)
    (Q := fun ε i W => H.Z.Exact Q ε.1 0 W ∧ Among ε.1 W (X'.self.embed '' h.pad b i) ∧ Among ε.1 (X'.self.embed '' h.pad b i) W) fun s => by
    obtain ⟨η, p, le⟩ := (s.eventually_all.2 fun i _ => eventually_le_nhds (Rat.cast_pos (K := ℝ) |>.2 i.2)).exists_gt
    refine (H.pad (h.B.isPolytope_cube.natCast_smul b) (half_pos p)).mono fun i k => ?_
    replace k : H.Z.Gen (η / 2) (((0 : ℚ) : ℝ) • Q) (X'.self.embed '' h.pad b i) := by rw [Rat.cast_zero, zero_smul]; exact k.subset (Set.image_image ..).le
    obtain ⟨trim, y, n, exact, dvd⟩ := k.exists_exact le_rfl mono
    refine ⟨(k.1.image trim).toFinset, fun ε m => ?_⟩
    have := le ε m; rw [Set.Finite.coe_toFinset]
    exact ⟨exact.mono (by linarith), ⟨y, by linarith, Set.forall_mem_image.2 fun s m => ⟨s, .inr m, dvd_sub_comm.1 (dvd s m)⟩⟩, y, by linarith, fun s m => ⟨_, .inr ⟨s, m, rfl⟩, dvd s m⟩⟩
  choose W trims using ex
  refine ⟨fun a => W (a.1 + 1) a.2, fun ε p => ?_⟩
  obtain ⟨η, z, lt⟩ := exists_pos_rat_lt p
  exact eventually_curry_iff.2 (.of_forall fun b => (trims (b + 1) ⟨η, z⟩).mono fun _ k => ⟨k.1.mono lt.le, k.2.1.mono lt.le, k.2.2.mono lt.le⟩)

variable {c : LevelIndexing I} {𝒰 : Ultrafilter I} {m : ℝ} {S : I → Whole X'.self.C X'.self.Fn} {O : ∀ q, Set (S q).U}

end AveragingModelData

end FormsAsCovers.Summit.Far.Halves.Half
