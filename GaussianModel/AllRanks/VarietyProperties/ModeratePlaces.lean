import GaussianModel.AllRanks.Values.Rank.Main
import GaussianModel.AllRanks.ShtukaField.Legs
import GaussianModel.AllRanks.VarietyProperties.Positivity

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Far Place FarHeightComposite Lower
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

variable (L n) in
theorem Sht.exists_rational : ∃ x : GenericPoint (matrices L) n, ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι),
    (∃ Y : ℕ → L.Sub ι, (∀ i, legField L n (Y i)) ∧ x.emb X = ulim x.𝒰 Y) ∧ ∀ Z, x.emb X = udiag x.𝒰 L Z → legField L n Z := by
  obtain ⟨x, h⟩ := GenericPoint.exists_int (W := matrices L) (n := n) (tendsto_shrink_stableRecedingFilter.comp tendsto_natCast_atTop_atTop)
  refine ⟨x, fun X => ?_⟩
  obtain ⟨Y, v, m⟩ := Sht.exists_values X
  have mem (i) : legField L n (Y (x.pt i)) := FarPoint.legField_invariant (m _) (let ⟨_, α, e⟩ := h i; fun a => e ▸ ⟨_, rfl⟩)
  refine ⟨⟨_, mem, v.emb_eq x⟩, fun Z e => (legField L n).closed.of_dist fun ε p => ?_⟩
  obtain ⟨i, d⟩ := ((tendsto_dist_ultralimit x.𝒰 (fun _ => Z) (Y <| x.pt ·)).eventually_lt_const (u := ε) (by rwa [← v.emb_eq, e, ulim_const_eq_ultrapowerDiagonal, dist_self])).exists
  exact ⟨_, mem i, d⟩

namespace Setting

theorem exists_places (𝓖 : Setting L n) : ∃ (S : ModeratePlaces (listed (heights 𝓖.sights)) (hyperfilter ℕ)) (ψ : _), ∃ᵐ x ∂S.μ, S.order (𝓖.u ψ) x ≠ 0 := by
  by_contra! no
  obtain ⟨d, dim⟩ : ∃ d, 2 * frank n = d + 1 := ⟨2 * frank n - 1, by have := fieldRank_pos n; omega⟩
  have pos : 0 < Volume.vol 𝓖.numbers (cube 𝓖.edge) := 𝓖.vol_cube ▸ one_pos
  obtain ⟨M, p, h⟩ := hasPlaces_units 𝓖.isUnits 𝓖.stable dim (isPolytope_cube _) (cube_nonneg _) pos (val := fun _ : Unit => 0) fun S s c =>
    ((ae_ball_iff c).2 fun ψ _ => no S ψ).mono fun x h => ⟨(), fun ψ m => by simp [h ψ m]⟩
  have all : ∀ ψ : Exponent n, ∃ b ≥ (0 : ℝ), ∀ j, (listed (heights 𝓖.sights) j).matrixSizes.Within (hyperfilter ℕ) (𝓖.u ψ) b := fun ψ => by
    choose b h using fun j => 𝓖.isUnits.bounded (listed_mem j) ψ
    obtain ⟨B, l⟩ := Finite.exists_le b
    exact ⟨max B 0, le_max_right .., fun j => (h j).mono ((l j).trans (le_max_left ..))⟩
  choose b z w using all
  obtain ⟨X, _, μ, G, -, -, le, ae⟩ := (h (b · * M) (fun ψ => mul_nonneg (z ψ) p.le) (by simpa [p.ne'] using w)).out (isPolytope_cube _) (cube_nonneg _) le_rfl
  let j : Fin (2 * frank n) := ⟨0, by omega⟩
  have split : cube 𝓖.edge = Toric.seg (𝓖.edge j) + cube fun i : {i // i ≠ j} => 𝓖.edge i := Fintype.sum_eq_add_sum_subtype_ne _ j
  have k := (edge_pos _ dim pos j).trans_le (le _ (by rw [split]; exact fun G => le_add_of_le_of_nonneg (le_max_left ..) (cube_nonneg _ G))
    (by rw [split, add_sub_cancel_left]; exact isPolytope_cube _))
  rw [integral_eq_zero_of_ae ((ae {𝓖.edge j} (by simp)).mono fun x ⟨_, e⟩ => by simp [Toric.seg, Toric.lin, ← e _ rfl])] at k
  exact k.false

theorem scalarlike (𝓖 : Setting L n) (ψ) : IsBoundedSelfAgreeing (listed (heights 𝓖.sights)) (hyperfilter ℕ) (𝓖.u ψ) := by
  refine ⟨fun i => InvertibleMatrixClass.over_top, ?_, fun b => ?_⟩
  · choose b h using fun j => 𝓖.isUnits.bounded (listed_mem j) ψ
    obtain ⟨B, l⟩ := Finite.exists_le b
    exact ⟨B, fun j => (h j).mono (l j)⟩
  refine (forall_heights (P := fun h => h.matrixSizes.Agree _ _ _)).2 (fun s m => ?_) _ (listed_mem b)
  have a := (𝓖.agrees m ψ).mono_left Nat.hyperfilter_le_atTop
  exact s.agree_of_gap a a

end Setting
end Grand
