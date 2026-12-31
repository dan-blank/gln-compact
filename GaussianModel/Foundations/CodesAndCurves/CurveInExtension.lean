import GaussianModel.Foundations.CodesAndCurves.UnscaledDerivation
import GaussianModel.Foundations.CodesAndCurves.Rigidity.Main
import GaussianModel.Foundations.CodesAndCurves.Rigidity.RankEstimatesPrice
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Defs

namespace GaussianFoundations.Probe
open RiemannRochFamily

instance richFamilyGivesCurve_of_riemannRoch [RiemannRoch] : RichFamilyGivesCurve := by
  refine ⟨fun {Z L} _ b A h inj (sym : Symmetric Neutral A) => ?_⟩
  let F : Family Z := ⟨L, A⟩
  obtain ⟨G, H, d, ⟨s⟩⟩ := Shadow.exists_solution (F := F) h sym inj
  have hG := Rich.derived (F := F) h d
  obtain ⟨c, eC, eA, -⟩ := (Symmetric.derived (F := F) sym h d).exists_curve hG (h.injective hG.1 inj) H
  obtain ⟨a, a0, low⟩ := (Symmetric.linear (F := F) sym h inj).le_ht
  have rich := h.map s.φ fun _ => s.covers
  obtain ⟨C, σ, hC, -⟩ := Rigidity.out c s.ψ (fun z => s.φ (A z)) rich.prices s.equivariant s.neutral_apply rich.bdl ⟨_, rich.ht_le⟩
    ⟨1, s.φ.ht_eq (h.bdl 1) ▸ ((mul_pos a0 (Z.exp_pos 1)).trans_le (low 1 _ (h.bdl 1) (by simpa [F]))).ne'⟩ (by rw [eC, eA]; exact s.twin)
  rw [eC] at hC
  refine ⟨s.K, _, s.φ, s.keeps, s.swaps, ?_⟩
  intro _
  obtain ⟨X, rfl, e, lip⟩ := (rich.mono (Q := C.toClass) fun _ _ _ => (hC _).2).exists_curve (h.injective rich.1 inj) σ fun u n g z K k =>
    sym.map h s.φ u n g z K (C.neutral k)
  exact ⟨X, e, fun n => (hC _).2 (s.covers n), lip⟩

end GaussianFoundations.Probe
