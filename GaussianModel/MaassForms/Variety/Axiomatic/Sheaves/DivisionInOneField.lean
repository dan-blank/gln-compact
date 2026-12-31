import GaussianModel.MaassForms.Variety.RiemannRoch.Sections
import GaussianModel.MaassForms.Variety.Cut.Systems

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Growth
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {V X P : Sys Ω} {N A W D B : Ω.Sub Unit} {U : Set Site} {ε δ η θ C : ℝ} {j : ℕ}

variable [Complete Ω]

theorem exists_complement (r : k.Rich) (s : k.Swaps F) (f : F A) (v : k V.source) (u : U.Countable) (n : On Uᶜ N) (a : On Uᶜ A)
    (cut : Sys.IsCut k V j η X (sys N A)) (D : Ω.Sub Unit) : ∃ (J : Fin j → Ω.Sub Unit) (K : _), Knife k V J ∧ (∀ l, On Uᶜ (J l) ∧ Indep D (J l)) ∧
      Maass.IsCut k J (η * exc N A) K N A ∧ On Uᶜ K ∧ K ⊓ A = ⊥ ∧ rk K = X.rank := by
  obtain ⟨J, knife, -⟩ := exists_knife (Fin j) r v ![N]
  obtain ⟨S, J, ⟨sub, sn, sa, sd⟩, knife, off⟩ := knife.exists_apart _
    ((Site.eventually_subset u).and <| (eventually_on N).and <| (eventually_on A).and (eventually_on D))
  have o (l) : On Uᶜ (J l) := On.mono (off l) (Set.compl_subset_compl.2 sub)
  obtain ⟨C, c, rfl⟩ := cut.exists_on knife (fun l => On.indep_compl sn (off l)) fun l => On.indep_compl sa (off l)
  obtain ⟨K, m, l, z, -, e⟩ := r.exists_compl_in (r.swaps_iff_le_exchangeable.1 s f) c.const
  obtain ⟨g, fix, new⟩ := exists_perm_off_family u (ι := fun _ => Unit) (X := Sum.elim J ![N, A]) (by simp [o, n, a]) fun _ : Unit => K
  have c := (c.sub m l).perm g
  obtain ⟨e₁, e₂, e₃⟩ : (∀ l, perm g (J l) = J l) ∧ perm g N = N ∧ perm g A = A := ⟨fun l => fix (.inl l), fix (.inr 0), fix (.inr 1)⟩
  simp only [e₁, e₂, e₃] at c
  exact ⟨J, _, knife, fun l => ⟨o l, On.indep_compl sd (off l)⟩, c, new (), by simpa [e₃, inf_comm] using congr(perm g $z), by simpa using e⟩

end
end Maass.Varieties.Printed.Sheaves
