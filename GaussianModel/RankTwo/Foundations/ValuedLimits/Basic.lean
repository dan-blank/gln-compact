import GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit
import GaussianModel.RankTwo.Foundations.ValuedLimits.IteratedLimit
import GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {I ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {θ c c' : ℝ}

namespace ValuedLimit
variable {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t)

section
variable (f : Mat ι κ) (X Y : ∀ i, (F i).Sub ι) [HasLim X] [HasLim Y]

theorem depths_test : Depths 𝒰 (fun i θ => t i θ f (X i)) (test · f (V.lim X)) (rk ((red (V.lim X)).map f)) (rk ((V.lim X).map f)) :=
  ⟨V.tendsto_test f X, fun p => rk_map_red_le_test _ _ p, fun p => test_le_rk_map _ _ p, tendsto_test_zero .., tendsto_test_atTop ..⟩

theorem depths_excess : Depths 𝒰 (fun i θ => (t i).exc θ (X i) (Y i)) (excMod · (V.lim X) (V.lim Y)) (exc (red (V.lim X)) (red (V.lim Y)))
    (exc (V.lim X) (V.lim Y)) := by
  have h := (V.depths_test (.fst + .snd : Mat (ι ⊕ ι) ι) fun i => (X i).prod (Y i)).sub (V.tendsto_rk Y)
  exact Depths.congr h (fun θ p => by rw [lim_prod, excMod_eq_test _ _ p])
    (by rw [lim_prod, Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, red.rk_eq]) (by rw [lim_prod, ← Lin.Sub.sup_eq_map, exc])

theorem tendsto_test_lim (p : 0 < θ := by positivity) : Tendsto (fun i => t i θ f (X i)) 𝒰 (𝓝 (test θ f (V.lim X))) := V.tendsto_test f X p

theorem tendsto_excMod (p : 0 < θ := by positivity) : Tendsto (fun i => (t i).exc θ (X i) (Y i)) 𝒰 (𝓝 (excMod θ (V.lim X) (V.lim Y))) :=
  (V.depths_excess X Y).tendsto p

end

variable {f : Mat ι κ} {X Y : ∀ i, (F i).Sub ι} {Z : ∀ i, (F i).Sub κ} {R : ∀ i, (F i).Sub (ι ⊕ κ)} [HasLim X] [HasLim Y] [HasLim Z] [HasLim R]

theorem test_lim_eq (h : Tendsto (fun i => t i θ f (X i)) 𝒰 (𝓝 c)) (p : 0 < θ := by positivity) : test θ f (V.lim X) = c :=
  tendsto_nhds_unique (V.tendsto_test f X p) h

theorem rk_map_le_iff : rk ((V.lim X).map f) ≤ c ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, t i θ f (X i) ≤ c + ε := (V.depths_test f X).top_le_iff
theorem le_rk_map_iff : c ≤ rk ((V.lim X).map f) ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, c ≤ t i θ f (X i) + ε := (V.depths_test f X).le_top_iff

theorem lim_le_iff : V.lim X ≤ V.lim Y ↔ ∀ θ > 0, Tendsto (fun i => (t i).exc θ (X i) (Y i)) 𝒰 (𝓝 0) := by
  rw [← (V.depths_excess X Y).top_le_iff_tendsto (exc_nonneg ..), (exc_nonneg ..).ge_iff_eq', excess_eq_zero₂]

end ValuedLimit
end RankTwoForms
