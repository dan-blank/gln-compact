import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixUpperBound

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

variable {R : Type} [Sections R] {Rel : Set (ℝ × R)} {a w t T D r ε : ℝ} {e c u u' m : R}

def Space.ideal (Y : Space R) (Rel : Set (ℝ × R)) (D : ℝ) : Submodule Y.Λ Y.Amb := ⨆ p : Rel, Y.im p.1.2 (D - p.1.1)

theorem Space.ideal_le (Y : Space R) (h : ∀ p ∈ Rel, p.2 ∈ sec R p.1) (D) : Y.ideal Rel D ≤ Y.Γ D := iSup_le fun p => by simpa using Y.im_le (h p p.2) (D - p.1.1)

def Space.core (Y : Space R) (T : ℝ) (X : Submodule Y.Λ Y.Amb) : Submodule Y.Λ Y.Amb := 
  Y.ideal {p | p.2 ∈ sec R p.1 ∧ Y.im p.2 (T - p.1) ≤ X ∧ p.1 ∈ Set.range Rat.cast} T

def Space.Flat (Y : Space R) (T : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] (s : R) (g : ι → R) (a : ι → ℝ),
  Y.G (Y.Γ T ⊓ (⨆ j, Y.im (g j) (a j)).comap (Y.act s)) (Y.core T (Y.Γ T ⊓ (⨆ j, Y.im (g j) (a j)).comap (Y.act s))) = 0

theorem Space.core_times (Y : Space R) {s : R} {X X'} (m : s ∈ sec R 0) (l : Y.times s X ≤ X') (h : Y.G X (Y.core T X) = 0) : Y.G (Y.times s X) (Y.core T X') = 0 :=
  Y.G.zero_trans (nonpos_iff_eq_zero.1 ((Y.G.map_le (Y.act s) ..).trans h.le)) <| Y.G.eq_zero <| (Y.times_iSup ..).trans_le <| iSup_le fun p =>
    le_iSup_of_le ⟨(p.1.1, s * p.1.2), by simpa using mul_mem_sec m p.2.1, (Y.times_mul ..).trans_le ((Y.times_mono p.2.2.1).trans l), p.2.2.2⟩ (Y.times_mul ..).ge

theorem Space.Flat.ideal {Y : Space R} (h : Y.Flat T) (rel : ∀ p ∈ Rel, p.2 ∈ sec R p.1) (s D) :
    Y.G (Y.Γ T ⊓ (Y.ideal Rel D).comap (Y.act s)) (Y.core T (Y.Γ T ⊓ (Y.ideal Rel D).comap (Y.act s))) = 0 := by
  refine nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  obtain ⟨S, near⟩ := exists_finset_near Y.G (A := fun p : Rel => Y.im p.1.2 (D - p.1.1)) (c := ε) (Y.ne_top (Y.ideal_le rel D)) (by simpa [Space.ideal])
  have := Y.core_times (X' := Y.Γ T ⊓ (Y.ideal Rel D).comap (Y.act s)) (const_mem (one_mem _))
    ((Y.times_one _).trans_le (inf_le_inf_left _ (comap_mono (iSup_comp_le (fun p : Rel => Y.im p.1.2 (D - p.1.1)) _)))) (h s (fun p : S => p.1.1.2) (D - ·.1.1.1))
  rw [Y.times_one] at this
  exact (Y.G.triangle ..).trans ((add_le_add (Y.G.inf_inf ..) this.le).trans (by simpa using (Y.G.comap_le ..).trans near.le))

structure Geometry.Loose (Y : Geometry R) : Prop where
  lim_le {ι : Type} [Fintype ι] {x : ℕ → R} {y : ι → ℕ → R} {t r : ℝ} {t' : ι → ℝ} : 0 ≤ r →
    (∀ ε > 0, ∀ᶠ n in atTop, Y.G (Y.im (x n) t) (⨆ j, Y.im (y j n) (t' j)) ≤ .ofReal (r + ε)) → ∀ᶠ L in Y.limits, Y.G (Y.im (L x) t) (⨆ j, Y.im (L (y j)) (t' j)) ≤ .ofReal r
  lim_mem {x : ℕ → R} {a : ℝ} : (∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, Y.G (Y.im (x n) t) (Y.Γ (a + t)) ≤ .ofReal ε) → ∀ᶠ L in Y.limits, L x ∈ sec R a

namespace Geometry
variable {Y : Geometry R}

theorem Loose.lim_ideal (h : Y.Loose) (rel : ∀ p ∈ Rel, p.2 ∈ sec R p.1) {x y : ℕ → R} (pos : 0 ≤ r)
    (l : ∀ ε > 0, ∀ᶠ n in atTop, Y.G (Y.im (x n) t) (Y.im (y n) T ⊔ Y.ideal Rel D) ≤ .ofReal (r + ε)) :
    ∀ᶠ L in Y.limits, Y.G (Y.im (L x) t) (Y.im (L y) T ⊔ Y.ideal Rel D) ≤ .ofReal r := by
  suffices ∀ η > 0, ∀ᶠ L in Y.limits, Y.G (Y.im (L x) t) (Y.im (L y) T ⊔ Y.ideal Rel D) ≤ .ofReal (r + η) from
    (eventually_countable_forall.2 fun k : ℕ => this _ (Nat.one_div_pos_of_nat (n := k))).mono fun L =>
      ge_of_tendsto' (x := atTop) (ENNReal.tendsto_ofReal (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r))
  intro η p
  obtain ⟨S, near⟩ := exists_finset_near Y.G (A := fun p : Rel => Y.im p.1.2 (D - p.1.1)) (c := .ofReal η) (Y.ne_top (Y.ideal_le rel D)) (by simpa [Space.ideal])
  have := h.lim_le (ι := Option S) (x := x) (t := t) (y := (·.elim y fun p _ => p.1.1.2)) (t' := (·.elim T (D - ·.1.1.1))) (r := r + η) (by positivity)
    fun ε q => (l ε q).mono fun n l => by
      rw [iSup_option, add_right_comm, ENNReal.ofReal_add (by positivity) p.le]
      exact (Y.G.triangle ..).trans (add_le_add l ((Y.G.sup_sup ..).trans (by simpa using near.le)))
  filter_upwards [this, eventually_all.2 fun p : S => Y.lim_const p.1.1.2] with L l e
  simp only [iSup_option, Option.elim, e] at l
  exact (Y.G.anti_right (sup_le_sup_left (iSup_comp_le (fun p : Rel => Y.im p.1.2 (D - p.1.1)) _) _)).trans l

variable {𝔤 : AddSubgroup R} (N : Y.IsColumns w 𝔤) (rel : ∀ p ∈ Rel, p.2 ∈ sec R p.1)
include N rel

variable (count : Rel.Countable)
include count

end Geometry
end FormsAsCovers.Blur
