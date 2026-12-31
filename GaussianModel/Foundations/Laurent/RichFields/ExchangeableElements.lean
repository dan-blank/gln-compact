import GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Op Filter Topology Set
open Galois (SubField SitedFieldEmbedding turn)
open Inertia (Rich)
variable {F L L' : Lin} [Tensor F] [Tensor L] [Tensor L'] {ι R : Type} [Finite ι] [OpField R] {I : Type*} {k N : SubField L} {X : L.Sub ι}

def asymptotic (l : Filter I) (σ τ : I → Emb L L') : Class L where
  Mem X := Tendsto (fun i => dist (σ i X) (τ i X)) l (𝓝 0)
  top := by simp [tendsto_const_nhds]
  inf h k := squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa using dist_inf_inf ..) (add_zero (0 : ℝ) ▸ h.add k)
  map h := squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa using dist_map_le ..) h
  comap h := squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa using dist_comap_le ..) h

theorem closed_asymptotic (l : Filter I) (σ τ : I → Emb L L') : (asymptotic l σ τ).Closed := fun _ _ => isClosed_of_closure_subset fun X h =>
  Metric.tendsto_nhds.2 fun ε p => by
    obtain ⟨Y, m, d⟩ := Metric.mem_closure_iff.1 h _ (div_pos p three_pos)
    filter_upwards [Tendsto.eventually_lt_const (div_pos p three_pos) m] with i e
    have := dist_triangle4 (σ i X) (σ i Y) (τ i Y) (τ i X)
    simp [dist_comm Y] at this ⊢; linarith

end GaussianFoundations.Laurent
