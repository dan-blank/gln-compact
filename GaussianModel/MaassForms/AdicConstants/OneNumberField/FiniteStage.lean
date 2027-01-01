import GaussianModel.MaassForms.AdicConstants.OneNumberField.AdmissibleOperators
import GaussianModel.Foundations.Cube.InfinitelyManySites.FiniteStage

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit NumberField IsDedekindDomain Filter Lin.Sub

variable {K : Type} [Field K] [NumberField K] (s : Type) [Fintype s] [DecidableEq s] (S : Finset (HeightOneSpectrum (𝓞 K))) (C D : ℝ)

structure WideStage extends Stage s S C D where
  wide (g) (a : Cube.Adm s S) : ∃ G, IsGraph (Module.toAddMonoidEnd (Op (Cube.Adm s S) s) F.L.M (.single g a)) G ∧ pre.Def G ∧
    ∀ E, Small a.1 E → pre.ht G ≤ pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) G

variable {s S C D}

theorem small_part {a : Cube.Adm s S} {E} (h : Small a.1 E) (p) : (coeffs s S).Small (places S p) a (part S p E) := fun b hb => by
  obtain τ | p := p; swap; exact h (some p.1) b hb
  have pos := Module.finrank_pos (R := ℚ) (M := K)
  refine (h none (Module.finrank ℚ K * b) ((inv_mul_lt_iff₀ (by positivity)).1 hb)).mono fun n h i j => ?_
  have h := h i j
  rw [mul_assoc, Real.exp_nat_mul] at h
  exact (norm_embedding_le_house _ τ).trans (le_of_pow_le_pow_left₀ pos.ne' (Real.exp_nonneg _) h)

namespace WideStage
variable (W : WideStage s S C D)

def op (g : Equiv.Perm (s → Bool)) (a : Cube.Adm s S) := Module.toAddMonoidEnd (Op (Cube.Adm s S) s) W.F.L.M (.single g a)

end WideStage
end Maass.First
