import ArtinConjecture.GaloisFields.Statements.ZetaTower.ExactLocalFactors
import ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.NormTwist
import ArtinConjecture.GaloisFields.LFunctions.FactorComparison.FamilyFactors
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology WithZero
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂
variable {K : Type} [Field K] [NumberField K]

theorem tendsto_of_val (w : RamanujanSelberg.Pl K) {z : ℕ → (LocalCorrespondence.lf w).K} {x : (LocalCorrespondence.lf w).K}
    (h : ∀ n : ℕ, Valued.v (z n - x) ≤ exp (-(n : ℤ))) : Tendsto z atTop (𝓝 x) := by
  rw [tendsto_nhds]
  intro U hU hx
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 (hU.mem_nhds hx)
  have hne : (MonoidWithZeroHom.ValueGroup₀.embedding (f := MonoidWithZeroHom.ofClass (Valued.v (R := (LocalCorrespondence.lf w).K))) γ.1 : WithZero (Multiplicative ℤ)) ≠ 0 := by simp
  set g : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding (f := MonoidWithZeroHom.ofClass (Valued.v (R := (LocalCorrespondence.lf w).K))) γ.1 with hg
  refine mem_atTop_sets.2 ⟨(-log g).toNat + 1, fun n hn => hγ ?_⟩
  show Valued.v.restrict (z n - x) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding, ← hg, ← exp_log hne]
  exact (h n).trans_lt (exp_lt_exp.2 (by omega))

theorem val_emb (w : RamanujanSelberg.Pl K) (a : K) : Valued.v (algebraMap K (LocalCorrespondence.lf w).K a) = w.valuation K a :=
  valuedAdicCompletion_eq_valuation' w a

theorem exists_near (w : RamanujanSelberg.Pl K) (x : (LocalCorrespondence.lf w).K) (n : ℕ) :
    ∃ a : K, Valued.v (algebraMap K (LocalCorrespondence.lf w).K a - x) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have he : Valued.v (algebraMap K (LocalCorrespondence.lf w).K (π ^ n)) = exp (-(n : ℤ)) := by
    rw [map_pow, map_pow, val_emb, hπ, ← exp_nsmul]; simp
  have hne : Valued.v.restrict (algebraMap K (LocalCorrespondence.lf w).K (π ^ n)) ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff, he]; exact exp_ne_zero
  have hs : {y : (LocalCorrespondence.lf w).K | Valued.v (y - x) ≤ exp (-(n : ℤ))} ∈ 𝓝 x :=
    Valued.mem_nhds.2 ⟨Units.mk0 _ hne, fun y hy => by
      have := (Valuation.restrict_lt_iff _).1 hy
      exact he ▸ this.le⟩
  obtain ⟨a, ha⟩ := (denseRange_algebraMap K w).exists_mem_open (isOpen_interior (s := {y : (LocalCorrespondence.lf w).K | Valued.v (y - x) ≤ exp (-(n : ℤ))}))
    ⟨x, mem_interior_iff_mem_nhds.2 hs⟩
  have h' := interior_subset ha
  exact ⟨a, h'⟩

theorem exists_approx (w : RamanujanSelberg.Pl K) (B : Finset (RamanujanSelberg.Pl K)) (a : K) (n : ℕ) : ∃ b : K,
    (∀ u, u ≠ w → u.valuation K b ≤ 1) ∧ (∀ u ∈ B, u ≠ w → u.valuation K b ≤ exp (-(n : ℤ))) ∧
    w.valuation K (b - a) ≤ exp (-(n : ℤ)) := by
  obtain ⟨r, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have d0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  let m : RamanujanSelberg.Pl K → ℕ := fun u => (-log (u.intValuation d)).toNat
  have hm : ∀ u : RamanujanSelberg.Pl K, exp (-(m u : ℤ)) ≤ u.intValuation d := fun u => by
    conv_rhs => rw [← exp_log (intValuation_ne_zero _ _ d0)]
    exact exp_le_exp.2 (by simp only [m]; omega)
  have hT : {u : RamanujanSelberg.Pl K | d ∈ u.asIdeal}.Finite := (Ideal.finite_factors (I := Ideal.span {d})
    (by simpa using d0)).subset fun u hu => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hu)
  let T : Finset (RamanujanSelberg.Pl K) := insert w (B ∪ hT.toFinset)
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun u => u.asIdeal)
    (fun u => n + m u) (fun u _ => u.prime) (fun u _ v _ h e => h (HeightOneSpectrum.ext e))
    (fun u => if u.1 = w then 1 else 0)
  have small : ∀ u ∈ T, ∀ z : 𝓞 K, z ∈ u.asIdeal ^ (n + m u) → u.intValuation z ≤ exp (-(n : ℤ)) * u.intValuation d := by
    intro u _ z hz
    refine ((intValuation_le_pow_iff_mem _ _ _).2 hz).trans ?_
    rw [show (-((n + m u : ℕ) : ℤ)) = -(n : ℤ) + -(m u : ℤ) by push_cast; ring, exp_add]
    exact mul_le_mul' le_rfl (hm u)
  have cB : ∀ u ∈ T, u ≠ w → u.valuation K (algebraMap _ K r / algebraMap _ K d * algebraMap _ K c) ≤ exp (-(n : ℤ)) := by
    intro u hu huw
    have hz := small u hu c (by simpa [huw] using hc u hu)
    simp only [map_mul, map_div₀, valuation_of_algebraMap]
    rw [div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ zero_le zero_le ?_
    exact (mul_le_mul' (intValuation_le_one u r) hz).trans (by rw [one_mul])
  refine ⟨algebraMap _ K r / algebraMap _ K d * algebraMap _ K c, fun u huw => ?_,
    fun u hu huw => cB u (by simp [T, hu]) huw, ?_⟩
  · by_cases hu : u ∈ T
    · exact (cB u hu huw).trans (exp_le_exp.2 (show -(n : ℤ) ≤ 0 by omega))
    · have hdu : u.intValuation d = 1 :=
        (intValuation_eq_one_iff (v := u)).2 fun h => hu (by simp [T, hT.mem_toFinset, h])
      simp only [map_mul, map_div₀, valuation_of_algebraMap, hdu, div_one]
      exact mul_le_one' (intValuation_le_one u r) (intValuation_le_one u c)
  · have hz := small w (by simp [T]) (c - 1) (by simpa using hc w (by simp [T]))
    rw [show algebraMap _ K r / algebraMap _ K d * algebraMap _ K c - algebraMap _ K r / algebraMap _ K d
        = algebraMap _ K r / algebraMap _ K d * algebraMap _ K (c - 1) by rw [map_sub, map_one]; ring]
    simp only [map_mul, map_div₀, valuation_of_algebraMap]
    rw [div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ zero_le zero_le ?_
    exact (mul_le_mul' (intValuation_le_one w r) hz).trans (by rw [one_mul])

theorem exists_seq (w : RamanujanSelberg.Pl K) (B : Finset (RamanujanSelberg.Pl K)) (x : (LocalCorrespondence.lf w).K) : ∃ b : ℕ → K,
    (∀ n u, u ≠ w → u.valuation K (b n) ≤ 1) ∧
    (∀ u ∈ B, u ≠ w → Tendsto (fun n => algebraMap K (LocalCorrespondence.lf u).K (b n)) atTop (𝓝 0)) ∧
    Tendsto (fun n => algebraMap K (LocalCorrespondence.lf w).K (b n)) atTop (𝓝 x) := by
  choose a ha using exists_near w x
  choose b h1 h2 h3 using fun n => exists_approx w B (a n) n
  refine ⟨b, h1, fun u hu huw => tendsto_of_val u fun n => ?_, tendsto_of_val w fun n => ?_⟩
  · rw [sub_zero, val_emb]; exact h2 n u hu huw
  · rw [show algebraMap K (LocalCorrespondence.lf w).K (b n) - x = algebraMap K (LocalCorrespondence.lf w).K (b n - a n) +
      (algebraMap K (LocalCorrespondence.lf w).K (a n) - x) by rw [map_sub]; ring]
    exact (Valued.v.map_add _ _).trans (max_le ((val_emb w _).trans_le (h3 n)) (ha n))

theorem stdPsi_unique {w : RamanujanSelberg.Pl K} {ψ ψ' : AddChar (LocalCorrespondence.lf w).K Circle} (h : ArtinSoluble.Z.IsStdPsi w ψ)
    (h' : ArtinSoluble.Z.IsStdPsi w ψ') : ψ = ψ' := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨b, hb, -, hx⟩ := exists_seq w ∅ x
  exact tendsto_nhds_unique (((h.1.tendsto x).comp hx).congr fun n => (h.2 _ (hb n)).trans (h'.2 _ (hb n)).symm)
    ((h'.1.tendsto x).comp hx)

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂
