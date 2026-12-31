import GaussianModel.Foundations.Motives.Reductions.Tower
import GaussianModel.Foundations.Motives.Reductions.Order
import GaussianModel.Foundations.Motives.PolynomialValues.Defs
import GaussianModel.Foundations.Motives.FlagCodes.HighProbability
import GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set Galois
open Integers (PrimePlace placesOver window most HoldsForMostPlaces primesIn mem_primesIn window_apply weight_pos most_iff Acts locDist)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {Q : PrimePlace L → Prop} {θ : PrimePlace L → Z}

theorem Arms.exists_near (pos : ∀ ω, Z.pos (θ ω) = Real.log ω.1) (e : Equidistributed D θ) (h : ∀ᶠ ω in most D, Q ω) {U : Set Z} (o : IsOpen U) {u} (m : u ∈ U) :
    ∀ᶠ t in atTop, ∃ ω, Q ω ∧ Z.real (-t) * θ ω ∈ U := by
  obtain ⟨f, one, zero, c, b⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := u))
    (o.inter ((isOpen_Ioo (a := Z.pos u - 1) (b := Z.pos u + 1)).preimage Z.continuous_pos)).isClosed_compl (by simpa)
  have p : 0 < ∫ z, f z := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c (fun z => (b z).1) (x := u) (by simp [one rfl])
  filter_upwards [(((most_iff.2 h 2).comp (tendsto_atTop_add_const_right _ (Z.pos u - 1) tendsto_id)).eventually_lt
    (ENNReal.tendsto_ofReal (e f f.continuous c)) (by simpa))] with t l
  by_contra! n
  have k ω (h : f (Z.real (-t) * θ ω) ≠ 0) : ¬Q ω ∧ Z.pos (θ ω) ∈ Ico (t + (Z.pos u - 1)) (t + (Z.pos u - 1) + 2) := by
    obtain ⟨a, b, c⟩ := not_not.1 (mt (@zero _) h)
    simp only [Z.pos_mul, Z.pos_real] at b c
    exact ⟨fun q => n ω q a, by linarith, by linarith⟩
  refine l.not_ge ?_
  rw [Function.comp, window_apply, tsum_eq_sum (s := primesIn 2 (t + (Z.pos u - 1))) fun p m => ?_]
  · refine (Finset.le_sum_of_subadditive _ (by simp) (fun _ _ => ENNReal.ofReal_add_le) ..).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [ENNReal.ofReal_mul (weight_pos p).le]
    exact mul_le_mul_right (integral_le_measure (fun _ _ => (b _).2) fun v q => (not_not.1 fun h => q (k _ h).1).le) _
  · have this v : f (Z.real (-t) * θ (p, v)) = 0 := not_not.1 fun h => m (mem_primesIn.2 (pos (p, v) ▸ (k _ h).2))
    simp [this]

variable (D) in
def Spreads (θ : PrimePlace L → Z) : Prop := ∀ Q ∈ most D, ∀ V ∈ 𝓝 1, ∀ᶠ t in atTop, ∀ z, Z.pos z = t → ∃ ω ∈ Q, z⁻¹ * θ ω ∈ V

theorem Spreads.near (s : Spreads D θ) (h : ∀ᶠ ω in most D, Q ω) {U : Set Z} (o : IsOpen U) {u} (m : u ∈ U) :
    ∀ᶠ t in atTop, ∃ ω, Q ω ∧ Z.real (-t) * θ ω ∈ U :=
  ((tendsto_atTop_add_const_right _ (Z.pos u) tendsto_id).eventually (s _ h _ ((o.preimage (continuous_const_mul u)).mem_nhds (by simpa)))).mono
    fun t k => (k (Z.real t * u) (by simp)).imp fun _ => .imp_right (by simp [mul_assoc, Z.real_neg])

structure CurveInverseLimit (F : Frobenii D) {N : SubField L} (ρ : Acts Z N) where
  frob : PrimePlace L → Z
  measurable_frob : Measurable frob
  pos_frob (x) : Z.pos (frob x) = Real.log x.1
  spreads : Spreads D frob
  isCode {X : L.Sub Unit} : N X → IsCode D frob fun z => ρ z X
  curves {V : Set Z} : V ∈ 𝓝 1 → ∃ (Z' : Flow) (q : Onto Z Z') (C : Curve D Z'), (∀ u, q u = 1 → u ∈ V) ∧
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, C.frob (p, v) = q (frob (p, v))
  galois : Z →ₜ* GalQ
  galois_frob {U : Set GalQ} : U ∈ 𝓝 1 → ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, galois (frob (p, v)) / F (p, v) ∈ U

variable {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} {X : L.Sub Unit} {ε : ℝ}

end GaussianFoundations.Motives
