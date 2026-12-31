import Mathlib
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.EllipticCurves.Conductor.RingRamificationGroups
open Polynomial
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.AutomorphismRamificationGroups
open TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup (InRamificationGroup)
variable {B : Type*} [CommRing B]

def AutInRamificationGroup (q : Ideal B) (i : ℕ) (σ : RingAut B) : Prop := ∀ z, σ z - z ∈ q ^ (i + 1)

theorem ram_mul {q : Ideal B} {i : ℕ} {σ τ : RingAut B} (a : InRamificationGroup q i σ) (b : InRamificationGroup q i τ) : InRamificationGroup q i (σ * τ) := fun z => by
  have := add_mem (a (τ z)) (b z)
  simpa using this

theorem ram_le {q : Ideal B} {i j : ℕ} {σ : RingAut B} (h : i ≤ j) (a : InRamificationGroup q j σ) : InRamificationGroup q i σ := fun z =>
  Ideal.pow_le_pow_right (by omega) (a z)

theorem ram_inv {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : InRamificationGroup q i σ) : InRamificationGroup q i σ⁻¹ := fun z => by
  have h := a (σ⁻¹ z)
  have e : σ (σ⁻¹ z) = z := by
    change (σ * σ⁻¹) z = z
    simp
  rw [e] at h
  have := neg_mem h
  simpa using this

theorem ram_conj {q : Ideal B} {i : ℕ} {δ σ : RingAut B} (h : ∀ y ∈ q, δ y ∈ q) (a : InRamificationGroup q i σ) :
    InRamificationGroup q i (δ * σ * δ⁻¹) := fun z => by
  have e : δ (δ⁻¹ z) = z := by
    change (δ * δ⁻¹) z = z
    simp
  have h1 := TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup.pow_stable h _ (a (δ⁻¹ z))
  rw [map_sub, e] at h1
  exact h1

theorem ram_stable {q : Ideal B} {i : ℕ} {σ : RingAut B} (a : InRamificationGroup q i σ) (n : ℕ) {x : B} (hx : x ∈ q ^ n) : σ x ∈ q ^ n :=
  TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup.pow_stable (fun y hy => by
    have h2 : σ y - y ∈ q := Ideal.pow_le_self (by omega) (a y)
    simpa using add_mem h2 hy) n hx

theorem ram_fin [IsDomain B] [IsNoetherianRing B] [Finite (RingAut B)] {q : Ideal B} (hq : q ≠ ⊤) :
    ∃ b, ∀ σ, InRamificationGroup q b σ → σ = 1 := by
  classical
  have h1 : ∀ σ : RingAut B, ∃ n, σ ≠ 1 → ¬ InRamificationGroup q n σ := by
    intro σ
    by_cases h : σ = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    obtain ⟨z, hz⟩ : ∃ z, σ z ≠ z := by
      by_contra hc
      push Not at hc
      exact h (RingEquiv.ext hc)
    have h2 : σ z - z ∉ (⨅ n, q ^ n) := by
      rw [Ideal.iInf_pow_eq_bot_of_isDomain q hq]
      simpa [sub_eq_zero] using hz
    rw [Ideal.mem_iInf] at h2
    push Not at h2
    obtain ⟨n, hn⟩ := h2
    exact ⟨n, fun _ a => hn (Ideal.pow_le_pow_right (by omega) (a z))⟩
  choose f hf using h1
  cases nonempty_fintype (RingAut B)
  refine ⟨Finset.univ.sup f, fun σ a => ?_⟩
  by_contra h
  exact hf σ h (TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup.ram_le (Finset.le_sup (Finset.mem_univ σ)) a)

theorem ram_pow_pow {q : Ideal B} {p : ℕ} {σ : RingAut B} (hp : (p : B) ∈ q) (a : InRamificationGroup q 1 σ) (c : ℕ) :
    InRamificationGroup q (1 + c) (σ ^ p ^ c) := by
  induction c with
  | zero => simpa using a
  | succ c ih =>
    have := TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup.ram_pow (by omega) hp ih
    rwa [← pow_mul, ← pow_succ, show 1 + c + 1 = 1 + (c + 1) by omega] at this

theorem ram_unif [IsDedekindDomain B] {q : Ideal B} [hq : q.IsMaximal] [Finite (B ⧸ q)] [Finite (RingAut B)] {σ : RingAut B}
    (hs : InRamificationGroup q 0 σ) {π : B} (h1 : π ∈ q) (h2 : π ∉ q ^ 2) {i : ℕ} (h : σ π - π ∈ q ^ (i + 1)) : InRamificationGroup q i σ := by
  let Γ : Subgroup (RingAut B) := q.inertia (RingAut B)
  let A : Subring B := FixedPoints.subring B Γ
  have : Algebra.IsInvariant A B Γ := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B Γ
  have hP : (q.under A).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  have q0 : q ≠ ⊥ := fun e => h2 (by
    have : π = 0 := by simpa [e] using h1
    simp [this])
  have hres := TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup.res_surj Γ (q.under A) q (fun γ z => γ.2 z)
  have key : ∀ (n : ℕ) (z : B), ∃ f : A[X], z - aeval π f ∈ q ^ n := by
    intro n
    induction n with
    | zero => intro z; exact ⟨0, by simp⟩
    | succ n ih =>
      intro z
      obtain ⟨f, hf⟩ := ih z
      obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ q0 (π ^ n) _ (Ideal.pow_mem_pow h1 n)
        (TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup.pow_notMem h1 h2 n) hf
      obtain ⟨a, ha⟩ := hres d
      refine ⟨f + C a * X ^ n, ?_⟩
      have e1 : z - aeval π (f + C a * X ^ n) = π ^ n * (d - algebraMap A B a) + e := by
        have : z - aeval π f = π ^ n * d + e := hde.symm
        simp only [map_add, map_mul, aeval_C, aeval_X, map_pow]
        linear_combination this
      rw [e1]
      refine add_mem ?_ he
      have := Ideal.mul_mem_mul (Ideal.pow_mem_pow h1 n) ha
      rwa [← pow_succ] at this
  have fix : ∀ a : A, σ (algebraMap A B a) = algebraMap A B a := fun a => a.2 ⟨σ, fun z => by
    simpa [pow_one] using hs z⟩
  have hpoly : ∀ f : A[X], σ (aeval π f) - aeval π f ∈ q ^ (i + 1) := by
    intro f
    have e1 : σ (aeval π f) = aeval (σ π) f := by
      rw [aeval_def, aeval_def]
      refine (hom_eval₂ f (algebraMap A B) (σ : B →+* B) π).trans ?_
      congr 1
      exact RingHom.ext fix
    rw [e1, aeval_def, aeval_def, ← eval_map, ← eval_map]
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub (σ π) π (f.map (algebraMap A B))
    rw [hc]
    exact Ideal.mul_mem_right _ _ h
  intro z
  obtain ⟨f, hf⟩ := key (i + 1) z
  have e : σ z - z = σ (z - aeval π f) - (z - aeval π f) + (σ (aeval π f) - aeval π f) := by
    rw [map_sub]; ring
  rw [e]
  exact add_mem (sub_mem (TotallyRealModularity.EllipticConductor.RingRamificationGroups.AutomorphismRamificationGroup.ram_stable hs _ hf) hf) (hpoly f)

end WeilDeligneDictionary.EpsilonArtinConductor.AutomorphismRamificationGroups₂.AutomorphismRamificationGroups
