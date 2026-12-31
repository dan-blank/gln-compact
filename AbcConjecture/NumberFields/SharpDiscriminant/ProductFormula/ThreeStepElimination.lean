module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Master
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem dLe_mono_right {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightedDegreeLE p dep K ω γ ≤ weightedDegreeLE p dep K ω γ' :=
  fun _ hQ => mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem one_mem_dLe {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω γ := by
  have h0 : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
    simpa using dLe_pow (p := p) (ω := ω) (γ := 0) (Q := (0 : O K dep)) (zero_mem _) 0
  exact dLe_mono_right h h0

theorem mem_mul_of_le {M M' N N' : Submodule K (O K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : O K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem dLe_mul_dLe_le {ω : ι → ℝ} (γ γ' : ℝ) :
    weightedDegreeLE p dep K ω γ * weightedDegreeLE p dep K ω γ' ≤ weightedDegreeLE p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => dLe_mul hQ hR

theorem mul_mem_mul_dLe {ω : ι → ℝ} {M : Submodule K (O K dep)} {s t : ℝ} {x y : O K dep}
    (hx : x ∈ M * weightedDegreeLE p dep K ω s) (hy : y ∈ weightedDegreeLE p dep K ω t) : x * y ∈ M * weightedDegreeLE p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact mem_mul_of_le le_rfl (dLe_mul_dLe_le s t) this

theorem mem_mul_dLe_of_le {ω : ι → ℝ} {M M' : Submodule K (O K dep)} {s s' : ℝ} {x : O K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weightedDegreeLE p dep K ω s) : x ∈ M' * weightedDegreeLE p dep K ω s' :=
  mem_mul_of_le hM (dLe_mono_right hs) hx

theorem mem_mul_dLe_of_mem {ω : ι → ℝ} {M : Submodule K (O K dep)} {s : ℝ} (hs : 0 ≤ s) {x : O K dep}
    (hx : x ∈ M) : x ∈ M * weightedDegreeLE p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_mem_dLe (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

theorem mem_span_sup_mul_of_mul_mem {N M : Submodule K (O K dep)} (hNM : N ≤ M) {v a g Y : O K dep}
    {k q s b : ℝ} (hv : v - (1 + a * g) ∈ N * weightedDegreeLE p dep K 1 k) (ha : a ∈ weightedDegreeLE p dep K 1 1)
    (hY : Y ∈ weightedDegreeLE p dep K 1 q) (hgY : g * Y ∈ M * weightedDegreeLE p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hkq : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weightedDegreeLE p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le le_sup_left (dLe_mono_right hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_dLe_of_le le_sup_right hs (mul_mem_mul_dLe hgY ha)
  · exact mem_mul_dLe_of_le (hNM.trans le_sup_right) hkq (mul_mem_mul_dLe hv hY)
end

theorem mem_null_succ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (O K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → O K fun _ : ι => n} {j : ℕ}
    {x : O K fun _ : ι => n} (h1 : x ∈ weightedDegreeLE p _ K 1 k) (h2 : x ∈ weightedDegreeLE p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ null₀ p K n k r ⊔ null p K n k r τ γ U j) * weightedDegreeLE p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem null₀_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (O K fun _ : ι => n)) : null₀ p K n k r ≤ null₀ p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (dLe_mono_right (Nat.cast_le.2 hk)))

end AbcNumberFields.SharpDiscriminant.Master
