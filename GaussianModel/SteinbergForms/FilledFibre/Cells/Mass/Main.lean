import GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.SaturatedAffinoid
import GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Charts
import GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.IntrinsicMass
import GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.FiniteGeneration

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Set SteinbergForms.Leaf Mass
open SteinbergForms.Local (ring limits Saturated Moving)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {n k m : ℕ} {S α ι ν : Type} {Y : Set S} {u : α → S → Cl}

variable [NeZero n] [Fintype ι] [Fintype ν]
variable {P : S → Set (Pt n)} {ρ : S → ι → Pt n → ℝ}

theorem Charts.regular {Z : ι → _} (X : Charts Y u P Z k) {F} (h : F ∈ regular (total Y P) (coords n u k)) (a J) :
    (fun y => X.c y a J fun z => F (y, z)) ∈ regular Y u := by
  obtain ⟨t, h⟩ := Eventually.exists h
  exact (X.along.and (eventually_ge_atTop (t.1, t.2.toRight))).mono fun s l => l.1 F (closed.over_mono (t := (s.1, _)) ⟨l.2.1, Finset.subset_disjSum.2 ⟨by simp, l.2.2⟩⟩ h) a J

omit [NeZero n] in
theorem Charts.hasDegree {Z : ι → _} (X : Charts Y u P Z k) {y} (m : y ∈ Y) : HasDegree (P y) (fun i z => Z i (y, z)) k (X.deg y) := ⟨_, _, _, _, _, X.split y m⟩

namespace Pieces
variable (h : Pieces Y u P ρ)
include h

theorem hasMass {y} (m : y ∈ Y) : HasMass (P y) (ρ y) (mass (P y) (ρ y)) := by
  obtain ⟨Z, a, H⟩ := h.exists_model one_half_pos one_pos
  obtain ⟨k, ⟨M⟩⟩ := H.exists
  obtain ⟨X⟩ := M.charts
  refine Classical.epsilon_spec (p := HasMass (P y) (ρ y)) ⟨X.deg y / ℓ ^ (k * (n * n)), fun ε p => ?_⟩
  obtain ⟨Z', a', H⟩ := h.exists_model (lt_min p one_half_pos) one_pos
  exact ⟨fun i z => Z' i (y, z), fun i z o => by simpa [max_assoc] using congr(max $(a' y m i z (.inl o)) ε), H.mono fun _ ⟨M⟩ => M.charts.elim fun X' =>
    ⟨_, X'.hasDegree m, (X.hasDegree m).unique (X'.hasDegree m) (fun i z o => a y m i z (.inl o)) (fun i z o => a' y m i z (.inl o)) one_half_lt_one
      (min_lt_of_right_lt one_half_lt_one) (div_mul_cancel₀ _ (NeZero.ne _)).symm⟩⟩

theorem exists_charts {ε R : ℝ} (p : 0 < ε) (l : R < 1) : ∃ Z : ι → S × Pt n → Cl, (∀ y ∈ Y, Agrees (P y ∪ {z | ‖z.entry‖ ≤ R}) (ρ y) ε fun i z => Z i (y, z)) ∧
    ∀ᶠ k in atTop, ∃ X : Charts Y u P Z k, ∀ y ∈ Y, X.deg y = mass (P y) (ρ y) * ℓ ^ (k * (n * n)) := by
  obtain ⟨Z, a, H⟩ := h.exists_model (lt_min p one_half_pos) l
  exact ⟨Z, fun y m i z o => by simpa [max_assoc] using congr(max $(a y m i z o) ε), H.mono fun _ ⟨M⟩ => M.charts.elim fun X =>
    ⟨X, fun y m => (h.hasMass m).degree (min_lt_of_right_lt one_half_lt_one) (fun i z o => a y m i z (.inl o)) (X.hasDegree m)⟩⟩

theorem finite_mass : ((fun y => mass (P y) (ρ y)) '' Y).Finite := by
  obtain ⟨Z, -, H⟩ := h.exists_charts one_pos one_pos
  obtain ⟨k, X, e⟩ := H.exists
  refine ((finite_Iic (Fintype.card X.ν)).image fun m : ℕ => (m / ℓ ^ (k * (n * n)) : ℚ)).subset (image_subset_iff.2 fun y m => ⟨X.deg y, ?_, by simp [e y m]⟩)
  obtain ⟨d, l, s⟩ := (X.split y m).exists_isSplit
  exact le_trans (Nat.cast_injective ((X.split y m).trace.symm.trans s.trace)).le l

theorem regular_mass (g : ℚ → Cl) : (fun y => g (mass (P y) (ρ y))) ∈ regular Y u := by
  classical
  obtain ⟨Z, -, H⟩ := h.exists_charts one_pos one_pos
  obtain ⟨k, X, e⟩ := H.exists
  have r : (fun y => (mass (P y) (ρ y) : Cl)) ∈ regular Y u := regular.congr (mul_mem
    (sum_mem (t := .univ) fun a _ => X.regular (coords_le h.saturated.le (X.β_mem a)) a 0) (regular.const ((ℓ : Cl) ^ (k * (n * n)))⁻¹)) fun y m => by
      rw [Pi.mul_apply, Finset.sum_apply, (X.split y m).trace, ← Rat.cast_natCast, e y m]; simp
  exact regular.congr (Algebra.adjoin_singleton_le r (Polynomial.aeval_mem_adjoin_singleton Cl _ (p := Lagrange.interpolate h.finite_mass.toFinset Rat.cast g))) fun y m =>
    (Polynomial.aeval_fn_apply ..).trans (Lagrange.eval_interpolate_at_node g Rat.cast_injective.injOn (h.finite_mass.mem_toFinset.2 ⟨y, m, rfl⟩))

theorem closed_snd : ∀ᶠ k in atTop, ∀ g ∈ ofLevel k (⋃ y ∈ Y, P y), (fun p => g p.2) ∈ closed (total Y P) (ring (coords n u k)) := by
  obtain ⟨Z, -, H⟩ := h.exists_model one_pos one_pos
  obtain ⟨R, R₁, bdd⟩ := h.bdd
  have cl {k f} (m : f ∈ ring (coords n u k)) := regular.closed (coords_le (P := P) h.saturated.le m)
  exact H.mono fun k ⟨M⟩ g m => (mem_ofLevel.1 m).elim fun _ => analytic_mem (φ := Prod.snd) (fun d i l => (M.exists_inv i one_pos l).imp fun _ => .imp_left cl)
    (fun _ => polys_mem R₁ (fun _ m => bdd _ m.1 _ m.2) (fun c _ => closed.const c) fun p => cl (mem_ring (coords n u k) (.inl p))) fun _ m => mem_biUnion m.1 m.2

theorem regular_snd {Ω} (a : Affinoid Ω) (sub : ∀ y ∈ Y, P y ⊆ Ω) : ∀ᶠ k in atTop, ∀ g ∈ ofLevel k Ω, (fun p => g p.2) ∈ regular (total Y P) (coords n u k) := by
  obtain ⟨Z, -, H⟩ := h.exists_model one_pos one_pos
  obtain ⟨R, R₁, bdd⟩ := h.bdd
  obtain ⟨s, a⟩ := a.eventually.exists
  filter_upwards [H, eventually_ge_atTop s.2] with k ⟨M⟩ le g m
  obtain ⟨𝕜, l, m⟩ := ((eventually_ge_atTop s.1).and m).exists
  have cl {f} (m : f ∈ ring (coords n u k)) := coords_le (P := P) h.saturated.le m
  have poly {f} (m : f ∈ Stage.polys n (𝕜, k)) : (fun p => f p.2) ∈ regular (total Y P) (coords n u k) :=
    ((eventually_ge_atTop (𝕜, ∅)).and (eventually_all.2 fun p => cl (mem_ring (coords n u k) (.inl p)))).mono fun t o =>
      polys_mem (φ := Prod.snd) R₁ (fun _ m => bdd _ m.1 _ m.2) (fun c m => algebraMap_mem _ (⟨c, o.1.1 m⟩ : t.1.field)) o.2 m
  refine (regular_of_affinoid (φ := Prod.snd) (U := total Y P) (v := coords n u k) (a.mono (t := (𝕜, k)) ⟨l, le⟩) (fun _ m => sub _ m.1 m.2) fun f a ε p => ?_).mono fun _ k => k g m
  obtain ⟨g, i, d, j, l⟩ := a ε p
  refine ⟨g * d⁻¹, (Stage.Analytic.of_polys i).mul ((Stage.Analytic.of_polys j).inv one_pos fun z m => (l z m).1), mul_mem (poly i) ?_, fun z m => (l z m).2⟩
  replace l (p) (m : p ∈ total Y P) : 1 ≤ ‖d p.2‖ := (l _ (sub _ m.1 m.2)).1
  obtain ⟨N, N₀, b⟩ := (regular.closed (poly j)).1
  obtain ⟨I, i, near⟩ := (closed.inv_mem one_pos (fun d i l => (M.exists_inv i one_pos l).imp fun _ => .imp_left fun m => regular.closed (cl m))
    (regular.closed (poly j)) l).2 _ (div_pos one_half_pos N₀)
  refine regular.inv (poly j) (cl i) fun p m => ?_
  have := norm_mul_le_of_le (b p m) (near p m)
  rwa [mul_sub, Pi.inv_apply, mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_le (l p m))), mul_div_cancel₀ _ N₀.ne', norm_sub_rev] at this

end Pieces

end SteinbergForms.Filling.Cells
