import AbelianVarieties.PadicPeriodBound.ConeSystems.ExponentialClassUnits
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.TightFamilies

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι : ExponentialSizeIndexSets b} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {Λ : Lt b}

theorem Tight.box {z z' : ∀ j, ι.ι j → (W j).M.F} (h : Tight W z) (h' : Tight W z') : Tight W fun j a => z j a ⊞₂ z' j a := fun ε hε => by
  obtain ⟨a, ha⟩ := h (ε / 4) (by positivity)
  obtain ⟨c, hc⟩ := h' (ε / 4) (by positivity)
  refine ⟨a + c, (ha.and hc).mono fun j k i => ?_⟩
  have := Fil.dist_clip_le_two_mul_of_within (x := z j i ⊞₂ z' j i) (R := a + c)
    (FilUltralimit.within_box (Fil.within_clip_self (z j i) a) (Fil.within_clip_self (z' j i) c))
  linarith [dist_box (z j i) (z' j i) ((z j i).clip a) ((z' j i).clip c), k.1 i, k.2 i]
theorem Tight.smul {z : ∀ j, ι.ι j → (W j).M.F} (h : Tight W z) (c : ℝ≥0) : Tight W fun j a => c • z j a := fun ε hε => by
  obtain ⟨a, ha⟩ := h (ε / (c + 1)) (by positivity)
  refine ⟨c * a, ha.mono fun j k i => ?_⟩
  have k := k i
  rw [Gr.filtration_clip_smul, HCone.dist_smul]
  rw [le_div_iff₀ (by positivity)] at k
  nlinarith [dist_nonneg (x := z j i) (y := (z j i).clip a)]
theorem tight_of {z : ∀ j, ι.ι j → (W j).M.F} {C : ℝ} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, nrm (z j a) ≤ C)
    (h' : ∀ j a, ∃ (c : ℝ≥0) (x : LeveledPartitionParty Name), x.Plus ∧ z j a = c • (W j).F x) : Tight W z := fun ε hε => by
  obtain ⟨a, ha⟩ := uniform_variable_laws.2.2 C ε hε
  refine ⟨a, h.mono fun j hi i => ?_⟩
  obtain ⟨c, x, p, e⟩ := h' j i
  have := hi i
  rw [e] at this ⊢
  exact ha _ _ x _ p this
theorem Sys.par_sq (S : Sys W b k) {z z' : ∀ j, (W j).M.F} (h : Tight W (ι := ι) fun j _ => z j) (h' : Tight W (ι := ι) fun j _ => z' j) :
    Tendsto (fun j => dist (z j) (z' j) ^ 2) b.U (𝓝 (dist (S.par (ι := ι) fun j _ => z j) (S.par fun j _ => z' j) ^ 2)) := by
  simpa using S.par_dist _ _ h h'
theorem Sys.inner_partitionPoint_of_tight (S : Sys W b k) {z z' : ∀ j, (W j).M.F} (h : Tight W (ι := ι) fun j _ => z j) (h' : Tight W (ι := ι) fun j _ => z' j) :
    Tendsto (fun j => ip (z j) (z' j)) b.U (𝓝 (ip (S.par (ι := ι) fun j _ => z j) (S.par fun j _ => z' j))) := by
  have t : Tight W (ι := ι) fun j _ => (0 : (W j).M.F) := by simpa using h.smul 0
  have e : S.par (ι := ι) (fun j _ => (0 : (W j).M.F)) = 0 := by simpa using S.par_smul 0 _ h
  simp only [ip, nrm, ← e]
  exact (((S.par_sq h t).add (S.par_sq h' t)).sub (S.par_sq h h')).div_const 2

end PeriodBoundConeSystems
