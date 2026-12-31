import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.TotalSpace
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.ProductWithLine
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Main

noncomputable section
namespace FormsAsCovers.Summit.Total
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField
open Real (exp exp_pos)
open GaussianFoundations (Lin World)
open _root_.FormsAsCovers.Summit.Exact (IsBase Positions moved)
open _root_.FormsAsCovers.Summit.Cover (HasNumbers)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {L : Lin} [World L] [Arith L] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

local notation "𝔷" => fun p => Chain.z (Pair.det (Prod.fst (place T p)))
local notation "𝔷′" => fun p => Chain.z (Chain.mirror (Pair.det (Prod.fst (place T p))))

def bandClass (s : ℝ) : T.P → ℝ := exp (-s) • 𝔷 + 𝔷′

variable {T} in
theorem pseudo_of_numbers {C s : ℝ} {G} (h : HasNumbers 𝔷 𝔷′ (C * exp (-s)) C G) (pos : 0 < C) (A : T.counted.Atlas) : A.model.Pseudo ((4 * C) • T.bandClass s - G) :=
  (T.arePencils.pseudo (X := A.model) rfl h (by positivity) pos).mono (le_of_eq (by rw [bandClass, smul_add, smul_smul, mul_assoc]))

theorem eventually_numbers : ∀ᶠ o in atTop, ∀ {Q : Type} [Divisors Q] {c : Q → Chain (Graph.base n)} {υ Z}, IsBase o c υ Z → ∃ M, ∃ C > 0, ∀ s, ∃ m,
    HasNumbers 𝔷 𝔷′ (C * exp (-s)) C m ∧ ∀ q p, c q = (Exact.scale (-s) (T.place p).1).det → exp (-s) * |Z q| ≤ m p + M * |exp (-s) * υ q| := by
  obtain ⟨j, C, pos, h⟩ := T.isSurface.exists_majorant
  filter_upwards [eventually_ge_atTop j] with o le Q _ c υ Z ⟨_, M, bound⟩
  refine ⟨|M| + 1, (|M| + 1) * C, by positivity, fun s => ?_⟩
  obtain ⟨m, k, l⟩ := h (Exact.shrink _ (-s))
  rw [show 𝔸.absDet (Exact.shrink (Graph.base n) (-s)).1 = exp (-s) from
    (Real.exp_log (𝔸.absDet_pos _)).symm.trans (congrArg exp (neg_injective Exact.shrink_position))] at k
  refine ⟨(exp (-s) * (|M| + 1)) • m, ?_, fun q p e => ?_⟩
  · convert k.smul (t := exp (-s) * (|M| + 1)) (by positivity) using 1 <;> field_simp
  have z : 0 ≤ m p := k.nonneg p
  grw [(bound q _ z fun f => e ▸ (l p f).trans (mul_le_mul_of_nonneg_right (f.gauge_mono le) z)).trans
    (mul_le_mul_of_nonneg_right (show M ≤ |M| + 1 by linarith [le_abs_self M]) (by positivity)), abs_mul, Real.abs_exp]
  dsimp; linarith

theorem eventually_isWall : ∀ᶠ o in atTop, ∀ {k} {Z : Positions T.P k × ℝ → ℝ}, IsBase o (fun x : _ × ℝ => (moved k (T.place · |>.1) x.1).det) Prod.snd Z →
    IsConvex Z → 0 ≤ Z → ∃ K : ℝ, ∃ C > (0 : ℝ), ∀ (A : T.counted.Atlas) s, ∃ t ∈ Set.Icc 0 K,
      A.model.line.IsWall (C • T.bandClass s ∘ Prod.fst) (t • FormsAsCovers.Near.Line.pt) fun x => exp (-s) * Z (Exact.place k (-s) x.1, exp s * x.2) := by
  filter_upwards [T.eventually_numbers] with o h k Z base c z
  obtain ⟨M, C, pos, h⟩ := h base
  refine ⟨2 * M, 4 * C, by positivity, fun A s => ?_⟩
  obtain ⟨m, num, l⟩ := h s
  refine (pseudo_of_numbers num pos A).exists_wall ?_ (fun _ => mul_nonneg (exp_pos _).le (z _)) fun x => ?_
  · exact .const_mul ((Exact.pulls_thin (exp s)⁻¹ ((Exact.pulls_place (-s)).map c)).congr (by simp [Exact.thin])) (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans ((l (Exact.place k (-s) x.1, _) x.1 rfl).trans_eq (by simp [Real.exp_neg]))

end FormsAsCovers.Summit.Total
