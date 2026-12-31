import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts

noncomputable section
namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c G y : Bop K} {θ ε δ r s t : ℝ} {R S T : Set Site} {α : Type}

theorem exists_common (F : Finset α) {y : α → Bop K} (c : T.Countable) (o : ∀ j, (y j).On Tᶜ) (θ : α → ℝ) :
    ∃ z : Bop K, z.On Tᶜ ∧ Deep 0 z ∧ (∀ t, z.colen t ≤ ∑ j ∈ F, (y j).colen (θ j)) ∧
      ∀ j ∈ F, ∀ a, Deep 0 a → (a * z).len (θ j) ≤ (a * y j).len (θ j) := by
  have l := fun j => (o j).lattice
  have w (j) (_ : j ∈ F) : (ball 0 : K.Mod Unit) ≲ (y j).lattice ⊔ ball (θ j) := by within
  obtain ⟨z, k, e⟩ := exists_lattice_off (M := ball 0 ⊓ F.inf fun j => (y j).lattice ⊔ ball (θ j)) c
    (Class.inf _ (by sites) (Class.finsetInf _ fun j _ => Class.sup _ (l j) (by sites)))
  refine ⟨z, k, deep_iff.2 (e ▸ inf_le_left), fun t => ?_, fun j m a d => ?_⟩
  · refine (len_mono_right _ le_sup_left (by rw [e]; exact .inf (.of_le le_rfl) (within_finsetInf_iff.2 w))).trans ?_
    rw [e, inf_comm, len_inf']; exact len_finsetInf_le F _ _ w
  · have := (a * y j).lattice_within
    rw [Bop.len, Bop.len, ← len_sup (a * y j).lattice]
    refine len_mono_left ?_ _
    rw [lattice_mul, lattice_mul, e]
    refine (act_mono _ (inf_le_right.trans (Finset.inf_le m))).trans ?_
    rw [act_sup]; exact sup_le_sup_left (by simpa using (norm_le_iff.1 d).act_le (θ j)) _

end SteinbergRankThree.Bop
