import GaussianModel.SteinbergRankThree.Adic.Place.ScalarExtension
import GaussianModel.SteinbergRankThree.Adic.Place.Padic
import GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations.Galois Maass Maass.Adic Half Filter Place
open GaussianFoundations hiding Admissible SizeLe
open GaussianFoundations.Motives (Qbar)

variable [Datum] {τ : Scale} {𝒱 : Ultrafilter ℕ} {ι : τ.outer 𝒱 → Type} {a : ∀ i, Matrix (ι i) (ι i) Cl}

theorem Ordinary.exists_rational (h : Ordinary a) (free : (𝒱 : Filter ℕ) ≤ atTop) (num : Qbar →+* Cl) :
    ∃ (J : Type) (_ : Fintype J) (c : J → Qbar) (b : J → ∀ i, Matrix (ι i) (ι i) ℚ), (∀ t, Levelwise (b t)) ∧
      (∀ t C, BoundedBy a C → ∀ D > C, BoundedBy (fun i => (b t i).map (algebraMap ℚ ℚ_[ℓ])) D) ∧
      ∀ (K : Lin) [Tensor K] [AdicAction (τ.outer 𝒱) K] R,
        ordMap K R a = ∑ t, ordMap K R fun i => num (c t) • ((b t i).map (algebraMap ℚ ℚ_[ℓ])).map (algebraMap ℚ_[ℓ] Cl) := by
  obtain ⟨J, b, c, e⟩ := exists_basis num
  obtain ⟨s, sum⟩ := exists_sum h b
  obtain ⟨φ, -, near⟩ := exists_near τ free
  have k (t : J) := bounded_coord h (b.coord t)
  refine ⟨s, inferInstance, (c ·), _, fun t => (near (k t)).1, fun t C l D p => (near (k t)).2.boundedBy ?_, fun K _ _ R => ?_⟩
  · filter_upwards [l, norm_coord_le h (b.coord t) (sub_pos.2 p)] with i l n u v
    exact (n u v).trans (by grw [l, ← Real.exp_add, ← add_mul, sub_add_cancel])
  rw [ordMap_congr R sum, ordMap_sum R fun t _ => ordinary_pure (k t) _, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun t _ => .symm ?_
  rw [e]
  refine ordMap_congr_null R ?_ (ordinary_pure ((k t).imp fun _ => (near (k t)).2.boundedBy) _) (ordinary_pure (k t) _)
  exact (nullMatrix_iff.2 (near (k t)).2).mono 1 ((exists_norm_le_exp _ (.toSpanSingleton ℚ_[ℓ] (b t))).mono fun i l r _ k p =>
    .trans (le_of_eq (congrArg _ (by simp [Algebra.smul_def]; ring))) (l _ _ (k p)))

end SteinbergRankThree
