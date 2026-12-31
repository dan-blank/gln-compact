import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OneSide.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {d : SheetWithZero 2 X} {e : X.Au → ℤ_[p]}
theorem t3_sd (p2 : p ≠ 2) (ly : ValuesAtPointsOverPoint₂) (h : IsSimpleZeroOffCusps A e d) {k : ℕ} {b : Fin k → X.Au → ℤ_[p]} (hb : ∀ i, A.IsPadicClass p (b i)) (sp : ∀ x, A.IsPadicClass p x → ∃ a : Fin k → ℤ_[p], ∑ i, a i • b i = x) {B} (io : Io' A d B) :
    ∃ (G : Fin k → ℂ_[p]⟦X⟧) (w : ℂ_[p]) (i : Fin k), w ≠ 0 ∧ w ^ 2 = dv d.φ d.z 1 ∧ (∀ i, G i ∈ convergentSeries₂ p) ∧ coeff 0 (G i) ≠ 0 ∧ (∀ (a : Fin k → ℤ_[p]) x, HasValueAtPoint₂ A (∑ i, a i • b i) d x → x = w * ∑ i, zC p (a i) * coeff 0 (G i)) ∧
      (∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, ∀ j, σ • (coeff 0 (G j) / coeff 0 (G i)) = coeff 0 (G j) / coeff 0 (G i)) → H.relIndex B = 0) ∧
      ∀ U e₁ d₁ (m : ℕ) (ϖ : ℂ_[p]), A.IsCoveringWithSameCusps U → IsSimpleZeroOffCusps U e₁ d₁ → LiesOverPoint₃ A d d₁ → Set.indicator U.J e = p ^ m • e₁ → ϖ ≠ 0 → ∃ φ : Fin k → _, (∀ i, IsFormSeriesOnSheet U (Set.indicator U.J (b i)) d₁ (φ i)) ∧ ∀ ε j (ι : Fin (j + 1) → Fin k),
        rs d₁.φ d₁.z (Fin.cons ε (φ ∘ ι)) = coeff j ((∏ t, C ((p : ℂ_[p]) ^ m / ϖ) * rescale (ϖ / w) (G (ι t))) * (C (ϖ / w) * rescale (ϖ / w) (mk (dv ε d₁.z)))) := by
  obtain ⟨o, n, z0, γ, ex⟩ := t3_z p2 h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (dv d.φ d.z 1) two_pos
  have w0 : w ≠ 0 := fun q => γ (by simp [← hw, q])
  choose φ l using fun i => ex _ (hb i)
  let G i := C w * mk (dv (φ i) d.z) * (mk fun i => dv d.φ d.z (i + 1))⁻¹
  have az (a : Fin k → ℤ_[p]) x (q : HasValueAtPoint₂ A (∑ i, a i • b i) d x) : x = w * ∑ i, zC p (a i) * coeff 0 (G i) := by
    obtain ⟨ψ, m, rfl⟩ := q
    rw [derivCoeff_formSeries_sum_smul p2 h l a m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [G, ← hw]; field_simp
  have rz {σ : padicAbsGaloisGroup p} {u v : ℂ_[p]} (v0 : v ≠ 0) (q : ∀ i, σ • coeff 0 (G i) * v = u * coeff 0 (G i)) : FixesValueRatiosAtPoint A d σ := fun f f' x x' r r' => by
    obtain ⟨a, rfl⟩ := sp f (r.elim fun _ m => m.1.2.2.1)
    obtain ⟨a', rfl⟩ := sp f' (r'.elim fun _ m => m.1.2.2.1)
    have s (a : Fin k → ℤ_[p]) : σ • (∑ i, zC p (a i) * coeff 0 (G i)) * v = u * ∑ i, zC p (a i) * coeff 0 (G i) := by
      rw [padicAbsGalois_smul_def, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← padicAbsGalois_smul_def, padicComplex_galois_smul_mul₂, mul_assoc, q, show σ • zC p (a i) = zC p (a i) from padicAbsGalois_smul_algebraMap σ _]; ring
    rw [az a x r, az a' x' r', padicComplex_galois_smul_mul₂, padicComplex_galois_smul_mul₂]
    exact mul_right_cancel₀ v0 (by linear_combination σ • w * w * ((∑ i, zC p (a' i) * coeff 0 (G i)) * s a - (∑ i, zC p (a i) * coeff 0 (G i)) * s a'))
  obtain ⟨i, i0⟩ : ∃ i, coeff 0 (G i) ≠ 0 := not_forall.1 fun q => by
    simpa using io ⊤ fun σ _ => rz (u := 0) one_ne_zero fun i => by rw [q i, padicAbsGalois_smul_def]; simp
  refine ⟨G, w, i, w0, hw, fun i => mul_mem (mul_mem (.of_forall fun _ => rescale_C_mem_tateAlgebra _ _) (derivCoeff_shift_mem_convergentSeries (l i).1 n z0 0)) (t3_inv (derivCoeff_shift_mem_convergentSeries o.1 n z0 1) (by simpa using γ)), i0, az,
    fun H q => io H fun σ s => rz (u := σ • coeff 0 (G i)) i0 fun j => ?_, fun U e₁ d₁ m ϖ le z y q ϖ0 => ?_⟩
  · have := q σ s j
    rw [padicAbsGalois_smul_def, map_div₀, div_eq_div_iff ((_root_.map_ne_zero _).2 i0) i0] at this
    exact this.trans (mul_comm _ _)
  · obtain ⟨o₁, -, -, -, ex₁⟩ := t3_z p2 z
    have L := (ly p X p2 A e d U e₁ d₁ h le z y).1
    choose φ₁ l₁ using fun i => ex₁ _ (hom_indicator_of_le (hb i) le)
    obtain ⟨ψ, c⟩ := ex₁ _ (hom_indicator_of_le o.2.2.1 le)
    have e : (p : ℂ_[p]) ^ m / ϖ * w * (ϖ / w) = p ^ m := by field_simp
    refine ⟨φ₁, l₁, fun ε j ι => coeff_eq_coeff_prod_rescale_mul (e.trans_ne (pow_ne_zero _ (NeZero.ne _))) (fun j => ?_) fun t => L _ _ _ (l _) (l₁ _)⟩
    rw [e, ← L _ _ _ o c, derivCoeff_formSeries_sum_smul p2 z (k := 1) (fun _ => o₁) (fun _ => p ^ m) (ψ := ψ) (by rwa [Fin.sum_univ_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← q])]; simp
end ProPGrothendieck.CurvesOverTowers
