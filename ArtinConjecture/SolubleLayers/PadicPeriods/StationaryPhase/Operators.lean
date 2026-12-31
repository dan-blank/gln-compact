import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.ShnirelmanIntegral
import ForMathlib.Compatibility.ShortNames

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  {F : (d → L.X) → R} {ρ ρ' : d → T} {g g' : Matrix d d (WittVector p κ)} {b b' : d → WittVector p κ}
  {m m' : (d → L.X) → T} {t : Idx p d → R}

theorem aff_one (x : d → L.X) : L.aff 1 b x = x + L.cen b := by
  ext i; simp [aff, cen, Matrix.one_apply]

@[simp] theorem aff_id (x : d → L.X) : L.aff 1 0 x = x := by ext i; simp [aff_one, cen]

theorem Adm.rad (h : L.Adm ρ g b) : Rad ρ := ⟨fun i => norm_pos_iff.1 ((norm_nonneg _).trans_lt (h.cen i)), h.lt⟩

theorem Adm.one (h1 : ∀ i, ‖ρ i‖ < 1) (h2 : ∀ i, ‖b i • L.ξ‖ < ‖ρ i‖) (h3 : ∀ i j, ‖ρ j‖ ^ p ^ f < ‖ρ i‖) : L.Adm ρ 1 b :=
  ⟨h1, h2, by simp, fun i j h => .inr ⟨by simp [h.symm], h3 i j⟩⟩

theorem Adm.near (h : L.Adm ρ g b) : L.Near (L.torus ρ) g b := fun i => by
  have h0 := norm_pos_iff.2 (h.rad.1 i)
  have ev {a : ℝ} (h : a < ‖ρ i‖) : ∀ᶠ r in 𝓝[<] ‖ρ i‖, a ≤ r := (le_mem_nhds h).filter_mono nhdsWithin_le_nhds
  have e1 : ∀ᶠ r in 𝓝[<] ‖ρ i‖, ∀ j ∈ Finset.univ.erase i, ∀ x ∈ L.torus ρ, ‖g i j • x j‖ ≤ r := by
    refine (eventually_all_finset _).2 fun j hj => ?_
    rcases h.off i j (by simpa using hj) with k | ⟨e, k⟩ <;> refine (ev k).mono fun r hr x hx => le_trans ?_ hr
    · exact hx j ▸ L.norm_smul _ _
    · simpa [hx j] using L.norm_dvd (k := 1) (by simpa using e) (x j)
  have e2 := ev (pow_lt_self_of_lt_one₀ h0 (h.lt i) (Nat.one_lt_pow (n := f) (by have := L.two_le; omega) hp.1.one_lt))
  obtain ⟨r, a1, a2, a3, a4⟩ := (e1.and (e2.and ((ev (h.cen i)).and self_mem_nhdsWithin))).exists
  refine ⟨h.diag i, r / ‖ρ i‖, (div_lt_one h0).2 a4, fun x hx => ?_⟩
  rw [hx i, div_mul_cancel₀ _ h0.ne']
  refine norm_sub_le_trans_ultrametric₂ ?_ ((L.c_smul _ _).trans (hx i ▸ a2))
  rw [L.norm_sub, aff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc, add_sub_cancel_left]
  exact norm_add_le_of_le_ultrametric₄ (norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans a3) fun j hj => a1 j hj x hx) a3

variable (L) in
def IsMul (m : (d → L.X) → T) : Prop := (∀ U, L.Dom U → L.IsLaurentAnalyticOn (.id p T) ∅ U m) ∧ ∀ x, ‖m x‖ ≤ 1

theorem IsMul.one : L.IsMul (1 : (d → L.X) → T) := ⟨fun _ _ => .const 1, by simp⟩
theorem IsMul.E (a : d → WittVector p κ) (z : L.X) : L.IsMul fun x => L.E (∑ j, a j • x j + z) :=
  ⟨fun _ h => (Hol.lin h a z).E h, by simp⟩

theorem weight_anti (h0 : ∀ i, ρ i ≠ 0) (h : ∀ i, ‖ρ i‖ ≤ ‖ρ' i‖) (β : Idx p d) :
    ‖τ.tm (mon ρ' (-β.1))‖ ≤ ‖τ.tm (mon ρ (-β.1))‖ := by
  refine τ.le ?_
  rw [norm_mon, norm_mon]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
    Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 (h0 i)) (h i) (by simpa using show (0 : ℚ) ≤ β.1 i from (β.2 i).le)

theorem _root_.ArtinSoluble.P.Phase.Teich.Conv.mono {V : Type} [SeminormedAddCommGroup V] {t : Idx p d → V} (ht : τ.Conv ρ t)
    (h0 : ∀ i, ρ i ≠ 0) (h : ∀ i, ‖ρ i‖ ≤ ‖ρ' i‖) : τ.Conv ρ' t :=
  squeeze_zero (fun _ => by positivity) (fun β => mul_le_mul_of_nonneg_left (weight_anti h0 h β) (norm_nonneg _)) ht

theorem sum_weight {ι : Type} (s : Finset ι) (c t : ι → R) {w : ℝ} (hw : 0 ≤ w) :
    ‖∑ i ∈ s, c i * t i‖ * w ≤ ∑ i ∈ s, ‖c i‖ * (‖t i‖ * w) := by
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le_of_le _ fun _ _ => norm_mul_le _ _) hw

theorem _root_.ArtinSoluble.P.Phase.Teich.Conv.sum {ι : Type} (s : Finset ι) (c : ι → R) {t : ι → Idx p d → R}
    (h : ∀ i ∈ s, τ.Conv ρ (t i)) : τ.Conv ρ fun α => ∑ i ∈ s, c i * t i α :=
  squeeze_zero (fun _ => by positivity) (fun _ => sum_weight _ _ _ (norm_nonneg _))
    (by simpa using tendsto_finsetSum s fun i hi => Tendsto.const_mul ‖c i‖ (h i hi))

variable [CompleteSpace R] (h : L.Adm ρ g b) (hm : L.IsMul m)
include h hm

end
end ArtinSoluble.P.Phase.LT
