import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Defs
import GaussianModel.MaassForms.RichFields.CompleteLattice

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Maass.Hall Finset

variable {K L : Lin} [Tensor K] [Tensor L] [Complete K] [Complete L] {κ I : Type} [Finite κ] {n : ℕ}

theorem crowd_mono {S : Set Site} {c : ℝ} {N N' : K.Sub κ} (l : N ≤ N') : crowd S c N ≤ crowd S c N' :=
  shadow_mono (Shadow.lawSupportedIn_ind N) (Shadow.lawSupportedIn_ind N') (fun t => by simp only [Flag.ind_apply]; split_ifs <;> simp [l]) Sᶜ c

variable {S : I → Set Site} {α : I → ℝ} {r : ℝ} {O T : Fin n → K.Sub Unit}

omit [Complete K] in
theorem Dependent.mono (h : Dependent S α r T) (l : ∀ m, T m ≤ O m) : Dependent S α r O := fun B ε p b =>
  (h B ε p b).imp fun _ k => ⟨k.1.trans (inf_le_inf_right _ fun _ x => Lin.Sub.mem_pi.2 fun m => l m (Lin.Sub.mem_pi.1 x m)), k.2⟩

theorem dependent_map (j : SitedFieldEmbedding K L) : Dependent S α r (fun m => j (O m)) ↔ Dependent S α r O := by
  refine forall₄_congr fun B ε _ _ => ⟨fun ⟨N, l, z, h⟩ => ?_, fun ⟨N, l, z, h⟩ => ⟨j N, by simpa using j.mono l, ?_, ?_⟩⟩
  · let M := ⨅ X : {X // N ≤ j X}, X.1
    have a : N ≤ j M := (le_iInf fun X => X.2).trans (j.map_iInf _).ge
    have b {X} (l : N ≤ j X) : M ≤ X := iInf_le_of_le ⟨X, l⟩ le_rfl
    exact ⟨M, b (by simpa using l), fun e => z (by simpa [e] using a), fun J m => b (((h J m).trans (crowd_mono a)).trans (crowd_map j).le)⟩
  · rwa [Ne, ← rk_eq_zero, j.rk_eq, rk_eq_zero]
  · simpa [crowd_map] using h

end SteinbergRankThree.Separation
