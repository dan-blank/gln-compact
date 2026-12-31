import AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.IteratedDifferences
noncomputable section
open Classical
namespace PadicSections.G.FiniteDifferences
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences
variable {O : Type} [CommRing O] {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] (m : Γ →* Tˣ)
theorem cm (a b : T) : a * b - b * a ∈ CommutatorSubmodule O T := Submodule.subset_span ⟨a, b, rfl⟩
theorem rot (g : Γ) (L : List Γ) (N : ℕ) : ∀ M : ℕ, D L (fun h => (m (g * h) : T) ^ N * (m h : T) ^ M - (m h : T) ^ (N + M) - N • (((m g : T) - 1) * (m h : T) ^ (N + M)))
    ∈ AugmentationPower O m (L.length + 2) ⊔ CommutatorSubmodule O T := by
  induction N with
  | zero => intro M; simp [D_zero]
  | succ N ih =>
    intro M
    have h1 := ((good_const (gen O m g)).mul (good_m.pow (M + 1))).mul ((good_m.pow N).del g) L
    rw [show 1 + 0 + (0 + 1) + L.length = (L.length + 1) + 1 by ring, J_succ] at h1
    have h2 := D_mem O (CommutatorSubmodule O T) L _ fun h => cm ((m (g * h) : T) ^ N) (((m g : T) - 1) * (m h : T) ^ (M + 1))
    convert add_mem (ih (M + 1)) (Submodule.add_mem_sup h1 h2) using 1
    rw [← D_add, ← D_add]; congr 1; ext h
    have e : ((m g : T) - 1) * (m h : T) ^ (M + 1) * (m h : T) ^ N = ((m g : T) - 1) * (m h : T) ^ (N + (M + 1)) := by
      rw [mul_assoc, ← pow_add, add_comm N]
    have e2 : (m (g * h) : T) ^ (N + 1) * (m h : T) ^ M = (m (g * h) : T) ^ N * (((m g : T) - 1) * (m h : T) ^ (M + 1)) + (m (g * h) : T) ^ N * (m h : T) ^ (M + 1) := by
      rw [pow_succ (m (g * h) : T), pow_succ' (m h : T)]; simp only [map_mul, Units.val_mul]; noncomm_ring
    rw [mul_sub (((m g : T) - 1) * _), e, e2, show N + 1 + M = N + (M + 1) by ring, succ_nsmul]; abel
def w (g : Γ) (L : List Γ) (i : ℕ) : T := ((m g : T) - 1) * D L fun h => ((m h : T) - 1) ^ i
theorem w_mem (g : Γ) (L : List Γ) (i : ℕ) : w m g L i ∈ AugmentationPower O m (L.length + 1) := by
  have := (good_const (gen O m g)).mul ((good_m.sub good_one).pow i) L
  rwa [add_zero, add_comm, J_succ, D_mul] at this
theorem w_zero (g a : Γ) (L : List Γ) : w m g (a :: L) 0 = 0 := by simp [w, D, D_zero]
theorem z_mem (L : List Γ) (N : ℕ) : D L (fun h => (m h : T) ^ N) ∈ J O m L.length := by
  simpa using (good_m (O := O) (m := m)).pow N L
theorem main (g : Γ) (L : List Γ) (N : ℕ) : D (g :: L) (fun h => (m h : T) ^ N) - N • ∑ i ∈ Finset.range (L.length + 1), N.choose i • w m g L i
    ∈ AugmentationPower O m (L.length + 2) ⊔ CommutatorSubmodule O T := by
  have h1 := rot (O := O) m g L N 0
  simp only [pow_zero, mul_one, add_zero, nsmul_eq_mul] at h1
  rw [D_sub, D_mul, D_mul] at h1
  have h2 : ∀ h, (m h : T) ^ N = ∑ i ∈ Finset.range (L.length + 1 + N), (N.choose i : T) * ((m h : T) - 1) ^ i := by
    intro h
    have := (Commute.one_right ((m h : T) - 1)).add_pow N
    rw [sub_add_cancel] at this
    rw [this, ← Finset.sum_subset (Finset.range_mono (show N + 1 ≤ L.length + 1 + N by omega))]
    · exact Finset.sum_congr rfl fun i _ => by simp [Nat.cast_comm]
    · intro i _ hi; rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp
  have h3 : ((m g : T) - 1) * D L (fun h => (m h : T) ^ N) = ∑ i ∈ Finset.range (L.length + 1 + N), N.choose i • w m g L i := by
    simp only [h2, D_sum, D_mul]
    simp only [Finset.mul_sum, w, ← nsmul_eq_mul, mul_smul_comm]
  have h4 : ∑ i ∈ Finset.range N, N.choose (L.length + 1 + i) • w m g L (L.length + 1 + i) ∈ AugmentationPower O m (L.length + 2) :=
    sum_mem fun i _ => nsmul_mem (anti (by omega) (by omega) (mulI (gen O m g) (D_mem O _ L _ fun h => pow_mem_augmentationPower (gen O m h) _))) _
  rw [h3, Finset.sum_range_add, ← nsmul_eq_mul] at h1
  convert add_mem h1 (Submodule.mem_sup_left (nsmul_mem h4 N)) using 1
  rw [D, smul_add]; abel
end PadicSections.G.FiniteDifferences
