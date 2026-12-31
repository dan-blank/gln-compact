import GaussianModel.MaassForms.Descent.Limit.Normalisation
import GaussianModel.MaassForms.RichFields.CancellationPoints
import GaussianModel.MaassForms.RichFields.UltralimitMaps
noncomputable section
namespace SteinbergRankThree.Turning
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent.Limit hiding exists_iso_off near_down exists_turn

variable {L : Lin} [Tensor L] [Complete L] {ι κ I : Type} [Finite ι] [Finite κ] {E : L.Sub ι} {F : L.Sub κ} {N : L.Sub Unit} {X X' : I → L.Sub Unit}
  {δ : ℝ} {S : Set Site} {k : SubField L} (rich : k.Rich)
include rich

theorem exists_iso_off (m : k E) (m' : k F) (c : S.Countable) (o : On Sᶜ E) (o' : On Sᶜ F) (r : rk E = rk F) :
    ∃ Φ, k Φ ∧ GraphIso Φ ⊥ E ⊥ F ∧ On Sᶜ Φ := by
  obtain ⟨Φ, q, h⟩ := rich.exists_graphIso (E := E) (F := F) (by simp) (by simpa) (by simp) (by simpa) bot_le bot_le (by simpa)
  obtain ⟨g, e, f⟩ := exists_perm_off c (X := E.prod F) (by sites) Φ
  have a : perm g E = E := by simpa using congr(($e).comap .inl)
  have b : perm g F = F := by simpa using congr(($e).comap .inr)
  exact ⟨_, k.perm_mem g q, by simpa [a, b] using h.hom (perm g).toHom, f⟩

theorem exists_turn [Finite I] (h : NearIso k δ ⊤ X ⊤ X') : ∃ Θ, k Θ ∧ IsPacking Θ ∧ ∀ i, dist (turn Θ (X i)) (X' i) ≤ δ := by
  obtain ⟨R, r, -, -, oX, oX'⟩ := exists_sites ⊤ ⊤ X X'
  obtain ⟨Q, Θ, mQ, mΘ, o, n, t, d⟩ :
      ∃ Q Θ, k Q ∧ k Θ ∧ On Rᶜ Q ∧ Q ≠ ⊥ ∧ GraphIso Θ ⊥ Q ⊥ Q ∧ ∀ i, dist (Θ.relImage (X i ⊓ Q)) (X' i ⊓ Q) ≤ δ * rk Q := by
    obtain ⟨Q, Q', Θ, mQ, mQ', mΘ, o, o', n, -, t, d⟩ := h R r
    simp only [top_inf_eq] at t d
    obtain ⟨Φ, mΦ, f, off⟩ := exists_iso_off rich mQ' mQ r o' o (by simpa using t.rk_sub.symm)
    refine ⟨Q, Φ.relComp Θ, mQ, by unfold relComp relSymm; in_class, o, n, iso_comp t f, fun i => ?_⟩
    rw [relImage_relComp, ← relImage_indep f (Z := X' i) (by sites)]
    exact (GaussianFoundations.dist_relImage ..).trans (by simpa using d i)
  obtain ⟨S, l, s, oQ⟩ := On.exists_countable o
  obtain ⟨A, a, oΘ⟩ := exists_on Θ
  obtain ⟨c, m, new⟩ := rich.exists_cancel (Class.bot _) mQ n.bot_lt s (by simp) oQ (a.union r)
  have u : c.down Q = ⊤ := by simpa using c.down_source (κ := Unit)
  have le : Θ ≤ Q.pow _ := rel_le_iff.2 fun x y r => by simpa [pow_sum] using ⟨t.mem_source.2 ⟨y, r⟩, t.mem_target.2 ⟨x, r⟩⟩
  have f {Z} (z : On R Z) : c.down (Z ⊓ Q) = Z := by rw [c.down_inf (by simp), u, inf_top_eq, c.down_off (by sites)]
  refine ⟨c.down Θ, m.down (Class.bot _) mΘ, isPacking_iff.2 ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · rw [← c.down_map (by sites) le, t.source, u]
  · rw [← c.down_comap (by simp), t.kernel, c.down_bot]
  · rw [← c.down_map (by sites) le, t.target, u]
  · rw [← c.down_comap (by simp), t.slack, c.down_bot]
  rw [turn_unit, ← f (oX i), ← f (oX' i), relImage, ← c.down_comap (by simp), ← c.down_inf (by simp), ← c.down_map (by sites) (inf_le_right.trans le)]
  exact (c.dist_down_le (by sites) (by sites)).trans ((div_le_iff₀ c.pos).2 (by simpa [relImage] using d i))

theorem exists_packing_near {R : L.Sub (Unit ⊕ Unit)} (r : k R) :
    ∃ Θ, k Θ ∧ IsPacking Θ ∧ dist Θ R ≤ 2 * (rk (R.comap .inl) + rk (R.comap .inr)) + (1 - rk R) := by
  obtain ⟨θ, m, b, d⟩ := rich.exists_bijective_near r
  refine ⟨θ.graph, m, isPacking_iff.2 (Copying.iso_iff.2 ⟨by simp, by simpa [Function.Surjective] using b.2, ?_⟩), by simpa using d⟩
  simp [map_eq_zero_iff _ b.1]

theorem eventually_packing {𝒰 : Ultrafilter I} {R : I → L.Sub (Unit ⊕ Unit)} [HasLim R] (m : ∀ i, k (R i)) (h : IsPacking (ulim 𝒰 R)) (p : 0 < δ) :
    ∀ᶠ i in 𝒰, ∃ Θ, k Θ ∧ IsPacking Θ ∧ dist Θ (R i) ≤ δ := by
  have t := (((tendsto_rk_ultralimit 𝒰 fun i => (R i).comap .inl).add (tendsto_rk_ultralimit 𝒰 fun i => (R i).comap .inr)).const_mul 2).add
    ((tendsto_rk_ultralimit 𝒰 R).const_sub 1)
  have g := isPacking_iff.1 h
  have r : rk (ulim 𝒰 R) = 1 := by simpa [g.source, g.slack] using (rk_map_fst_add (ulim 𝒰 R)).symm
  filter_upwards [t.eventually_le_const (u := δ) (by simpa [g.kernel, g.slack, r])] with i l
  exact (exists_packing_near rich (m i)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans l⟩

end SteinbergRankThree.Turning
