import Mathlib
namespace ArtinSoluble.TorusCoord
variable {p : ℕ} [hp : Fact p.Prime]

theorem smul_mem_of_isClosed {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [ContinuousSMul ℤ_[p] M] (H : AddSubgroup M) (hH : IsClosed (H : Set M)) (a : ℤ_[p]) {x : M}
    (hx : x ∈ H) : a • x ∈ H := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => a • x ∈ H) a
    (hH.preimage (f := fun a : ℤ_[p] => a • x) (by fun_prop)) fun n => ?_
  rw [Nat.cast_smul_eq_nsmul]; exact H.nsmul_mem hx n

theorem isUnit_two (h2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have : IsUnit ((2 : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out Nat.prime_two).2 h2
  simpa using this

theorem toZMod_eq_iff {x y : ℤ_[p]} : PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

open Polynomial in
theorem exists_sqrt (h2 : p ≠ 2) {u : ℤ_[p]} (hu : PadicInt.toZMod u = 1) :
    ∃ s : ℤ_[p], s ^ 2 = u ∧ PadicInt.toZMod s = 1 := by
  have h1 : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.1 (isUnit_two h2)
  have hd : aeval (1 : ℤ_[p]) (derivative (X ^ 2 - C u : ℤ_[p][X])) = 2 := by simp; norm_num
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma (p := p) (F := (X ^ 2 - C u : ℤ_[p][X])) (a := 1) (by
    rw [hd, h1]
    simpa using (toZMod_eq_iff (x := 1) (y := u)).1 (by simp [hu]))
  rw [hd, h1] at hz1
  exact ⟨z, by simpa [sub_eq_zero] using hz, by simpa using toZMod_eq_iff.2 hz1⟩

theorem norm_sq_sub_sq (h2 : p ≠ 2) {s t : ℤ_[p]} (hs : PadicInt.toZMod s = 1)
    (ht : PadicInt.toZMod t = 1) : ‖s ^ 2 - t ^ 2‖ = ‖s - t‖ := by
  have h1 : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.1 (isUnit_two h2)
  have : ‖s + t‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have a := (toZMod_eq_iff (x := s + t) (y := 0)).2 (by simpa using h)
    have b := (toZMod_eq_iff (x := (2 : ℤ_[p])) (y := 0)).1 (by
      rw [← a, map_add, hs, ht, map_ofNat]; norm_num)
    simp [h1] at b
  rw [sq_sub_sq, norm_mul, this, one_mul]

theorem sqrt_unique (h2 : p ≠ 2) {s t : ℤ_[p]} (hs : PadicInt.toZMod s = 1)
    (ht : PadicInt.toZMod t = 1) (h : s ^ 2 = t ^ 2) : s = t := by
  have := norm_sq_sub_sq h2 hs ht
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

theorem exists_sqrt_hom (h2 : p ≠ 2) {G : Type*} [Group G] [TopologicalSpace G] (e : G →* ℤ_[p]ˣ)
    (hc : Continuous e) (h1 : ∀ g, PadicInt.toZMod (e g : ℤ_[p]) = 1) :
    ∃ s : G →* ℤ_[p]ˣ, (∀ g, s g ^ 2 = e g) ∧ (∀ g, PadicInt.toZMod (s g : ℤ_[p]) = 1) ∧
      Continuous fun g => (s g : ℤ_[p]) := by
  choose s hs hs1 using fun g => exists_sqrt h2 (h1 g)
  let s' : G →* ℤ_[p] :=
    { toFun := s
      map_one' := sqrt_unique h2 (hs1 _) (by simp) (by simp [hs])
      map_mul' := fun g h => sqrt_unique h2 (hs1 _) (by simp [hs1]) (by simp [hs, mul_pow]) }
  refine ⟨s'.toHomUnits, fun g => Units.ext (hs g), hs1, ?_⟩
  have hc' := Units.continuous_val.comp hc
  rw [continuous_iff_continuousAt] at hc' ⊢
  intro g
  have := hc' g
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero] at this ⊢
  refine this.congr fun h => ?_
  simp only [Function.comp, ← hs]
  exact norm_sq_sub_sq h2 (hs1 _) (hs1 _)

end ArtinSoluble.TorusCoord
