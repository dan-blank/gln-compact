import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic

namespace ArtinSoluble.Charts
open Matrix Function Module

variable {m n ι R S T : Type} [Fintype m] [Fintype n] [CommRing R] [CommRing S] [CommRing T]

private lemma exists_rows {k : Type} [Field k] (A : Matrix m n k) {r : ℕ} (h : r ≤ A.rank) :
    ∃ a : Fin r → m, LinearIndependent k (A.submatrix a id).row := by
  rw [rank_eq_finrank_span_row] at h
  obtain ⟨f, hf, -, hl⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range A.row)
  choose a ha using hf
  obtain rfl : (fun i => A.row (a i)) = f := funext ha
  exact ⟨a ∘ Fin.castLE h, hl.comp _ (Fin.castLE_injective h)⟩

theorem le_rank_iff [IsDomain R] (A : Matrix m n R) (r : ℕ) :
    r ≤ A.rank ↔ ∃ (a : Fin r → m) (b : Fin r → n), (A.submatrix a b).det ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨a, b, h⟩ => by simpa [rank_of_det_ne_zero h] using A.rank_submatrix_le a b⟩
  let f := algebraMap R (FractionRing R)
  have h1 : r ≤ (A.map f).rank := by
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
    have h2 : LinearIndependent (FractionRing R) fun i => f ∘ (v i).1 :=
      linearIndependent_algebraMap_comp_iff.2 (hv.map' (Submodule.subtype _) (Submodule.ker_subtype _))
    rw [← Fintype.card_fin r, ← finrank_span_eq_card h2]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := (v i).2
    exact ⟨f ∘ x, funext fun j => (f.map_mulVec A x j).symm.trans (congrArg f (congrFun hx j))⟩
  obtain ⟨a, ha⟩ := exists_rows _ h1
  obtain ⟨b, hb⟩ := exists_rows ((A.map f).submatrix a id)ᵀ (r := r) (by
    rw [rank_transpose, ha.rank_matrix]; simp)
  refine ⟨a, b, fun h0 => ?_⟩
  rw [linearIndependent_rows_iff_isUnit, isUnit_iff_isUnit_det, ← det_transpose] at hb
  exact hb.ne_zero ((f.map_det (A.submatrix a b)).symm.trans (by rw [h0, map_zero]))

theorem rank_map_le_rank_map [IsDomain S] [IsDomain T] {e : R →+* S} (he : Injective e) (π : R →+* T)
    (A : Matrix m n R) : (A.map π).rank ≤ (A.map e).rank := by
  obtain ⟨a, b, h⟩ := (le_rank_iff (A.map π) _).1 le_rfl
  refine (le_rank_iff _ _).2 ⟨a, b, fun h0 => h ((π.map_det (A.submatrix a b)).symm.trans ?_)⟩
  rw [(map_eq_zero_iff e he).1 ((e.map_det (A.submatrix a b)).trans h0), map_zero]

variable [Fintype ι] [DecidableEq ι]

def defect (J : Finset ι) (B : Matrix ι ι R) (J' : Finset ι) (B' : Matrix ι ι R) : Matrix ι ι R :=
  (frame J' B').submatrix (complementCoordinate J) id - B * (frame J' B').submatrix (sel J) id

@[simp] lemma defect_self (J : Finset ι) (B B' : Matrix ι ι R) : defect J B J B' = B' - B := by
  simp [defect]

end ArtinSoluble.Charts
