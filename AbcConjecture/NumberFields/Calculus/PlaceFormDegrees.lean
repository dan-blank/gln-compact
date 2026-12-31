import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.Substitution
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section degpf
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem emb_eq_rename :
    emb (κ := κ) (φ := φ) (s := s) p n =
      rename (PowerLocus.vmap (dep' := fun _ : ι => n) (dep := templateDepth ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem emb_dLe {γ : ℝ} {Q : O (JetTheory.Kb p) (fun _ : ι => n)} (hQ : Q ∈ weightedDegreeLE p _ _ 1 γ) :
    emb (κ := κ) (φ := φ) (s := s) p n Q ∈ weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) 1 γ := by
  rw [emb_eq_rename]
  exact PowerLocus.rename_dLe _ hQ

theorem bar_dLe (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (JetTheory.Kb p)) (hP : P.totalDegree ≤ k) :
    bar p (fun _ : ι => n) (JetTheory.Kb p) P ∈ weightedDegreeLE p (fun _ : ι => n) (JetTheory.Kb p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := bar_mem_dEq (p := p) (K := JetTheory.Kb p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine mem_dLe.2 fun a ha => ?_
  rw [mem_dEq.1 h a ha]
  have hδk : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hδk

end degpf

end AbcNumberFields.BlockC
