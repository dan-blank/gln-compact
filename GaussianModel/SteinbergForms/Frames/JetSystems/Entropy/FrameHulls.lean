import GaussianModel.SteinbergForms.Frames.JetSystems.Entropy.HullIntegralCost
import GaussianModel.SteinbergForms.Frames.JetSystems.JetBundle

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Cell G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}

theorem jetVar_sys (e : S.IsCell E) (a : v.field A) : v.jetVar E (sys N A) = v.acts E (N ⊓ A) A / exc N A := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm N A
  rw [jetVar, Sys.rank_sys, s, k, ← v.acts_perm e a g (N ⊓ A)]; simp

end SteinbergForms.Variety.Var
