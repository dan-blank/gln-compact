import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

namespace TowerCopyTaylorExpansion
open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (dLe_of_le dLe_of_degFil dGe_of_indFil dGt_of_dGe towerIndicator_univ towerIndicator_nonneg)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem isobaric_sub {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {g : ℤ} {a b : WittVector p S}
    (ha : WittJetsTheory.ComponentsInFiltration Φ g m a) (hb : WittJetsTheory.ComponentsInFiltration Φ g m b) : WittJetsTheory.ComponentsInFiltration Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem ev_monomial_mem' {S : Type} [CommRing S] [Algebra K S] {Φ : WittJetsTheory.Fil S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WittJetsTheory.ComponentsInFiltration Φ g m (z l))
    (I : Mon (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (tw p I l : ℤ)) :=
  ev_mem_fil Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem cast_tw' (g : ℤ) (I : Mon (fun _ : σ => m + 1)) :
    ((g * ∑ l, (tw p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * deg p 1 I := by
  rw [deg_eq_tw]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem ev_monomial_dLe' (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (O K dep)} {g : ℤ}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p dep K (m + 1) T) g m (z l)) (I : Mon (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weightedDegreeLE p dep K (towerIndicator T) (g * deg p 1 I) := by
  rw [← cast_tw']
  exact dLe_of_degFil hn (ev_monomial_mem' (Φ := degFil p dep K (m + 1) T) (WittJetsTheory.filLe_mono _)
    (fun c => WittJetsTheory.C_mem_filLe _ c) hz I c)

theorem ev_dLe' (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (O K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (degFil p dep K (m + 1) T) g m (z l)) {A : O K (fun _ : σ => m + 1)}
    (hA : A ∈ weightedDegreeLE p _ K 1 γ) : ev K _ z A ∈ weightedDegreeLE p dep K (towerIndicator T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => dLe_of_le (fun _ => le_rfl) ?_ (ev_monomial_dLe' hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_dLe.1 hA a ha) (by exact_mod_cast hg)

theorem ev_monomial_indGt' (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p σ (O K dep)}
    (hz : ∀ l, WittJetsTheory.ComponentsInFiltration (indFil dep K (m + 1) T y) (-1) m (z l)) {I : Mon (fun _ : σ => m + 1)}
    (hI : γ < deg p 1 I) : ev K _ z (monomial I 1) ∈ indGt dep K y (towerIndicator T) γ := by
  have h := ev_monomial_mem' (K := K) (Φ := indFil dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittJetsTheory.filLe_mono _ hxy hP)
    (fun c => by
      show tr dep K y (algebraMap K _ c) ∈ (WittJetsTheory.filLe K _).F 0
      rw [AlgHom.commutes]
      exact WittJetsTheory.C_mem_filLe _ c) hz I 1
  rw [neg_mul] at h
  have h' := dGe_of_indFil hn h
  rw [cast_tw', Int.cast_one, one_mul] at h'
  exact dGt_of_dGe hI h'
end gen

section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def xc (i : Fin s) : Pt p ι (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) :=
  fun l => templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def xm : Pt p ι (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) :=
  fun l => templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem copyPoint_add_difference (i : Fin s) : xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i + dlt (κ := κ) (φ := φ) (n := m + 1) p i =
    xm (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, xc, xm, dlt]
  abel

theorem eval_mainPoint (C : O (JetTheory.Kb p) (fun _ : ι => m + 1)) :
    ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xm (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      emb (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xm (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      emb (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, emb, rename_X]
    show (uni p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [uni, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < templateDepth ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem eval_copyPoint (i : Fin s) (C : O (JetTheory.Kb p) (fun _ : ι => m + 1)) :
    ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      embedCopy (κ := κ) (φ := φ) p i C := by
  have : ev (JetTheory.Kb p) (fun _ : ι => m + 1) (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      embedCopy (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ev_X, embedCopy, rename_X]
    show (uni p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [uni, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < templateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

theorem templateUniversalPoint_isobaric_ite (T : Finset (TemplateTower ι κ φ s)) (t : TemplateTower ι κ φ s) (ht : templateDepth ι κ φ (m + 1) s t = m + 1) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (uni_isobaric_degFil T t m).of_eq (by rw [ht, Nat.sub_self, pow_zero])

theorem templateUniversalPoint_isobaric_one (T : Finset (TemplateTower ι κ φ s)) (t : TemplateTower ι κ φ s) (ht : templateDepth ι κ φ (m + 1) s t = m + 1) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) T) 1 m
      (templateUniversalPoint (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (templateUniversalPoint_isobaric_ite T t ht).mono (WittJetsTheory.filLe_mono _) (by split_ifs <;> norm_num)

theorem delta_isobaric_one (T : Finset (TemplateTower ι κ φ s)) (i : Fin s) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) T) 1 m
      (dlt (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  isobaric_sub (templateUniversalPoint_isobaric_one T _ rfl) (templateUniversalPoint_isobaric_one T _ rfl)

theorem copyPoint_mem_degreeFiltration_univ (i : Fin s) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) Finset.univ) 1 m
      (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (templateUniversalPoint_isobaric_ite Finset.univ _ rfl).of_eq (by simp)

theorem copyPoint_mem_degreeFiltration_of_lt {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (degFil p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (m + 1) (StageTowers κ i')) 0 m
      (xc (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : TemplateTower ι κ φ s) ∉ StageTowers κ i' := by
    simp [StageTowers, not_le.2 hi]
  exact (templateUniversalPoint_isobaric_ite (StageTowers κ i') _ rfl).of_eq (by simp [h])

theorem main_mem_towerSet (i : Fin s) (l : ι) : (.inl l : TemplateTower ι κ φ s) ∈ StageTowers κ i := by
  simp [StageTowers]

theorem copy_mem_towerSet (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : TemplateTower ι κ φ s) ∈ StageTowers κ i := by
  simp [StageTowers]

end pts

end TowerCopyTaylorExpansion

end AbcNumberFields.BlockC
