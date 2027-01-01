import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.SmallLevel
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaEigenvalues
open Z.K (cob cob_add cob_smul cob_zero cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] {X : Frame Q K 𝒦} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {S : Set (RamanujanSelberg.Pl K)} {L L₁ : Level K N R δ}
open AdelicRules
set_option maxHeartbeats 800000

theorem sum_section {G A : Type} [Group G] [AddCommMonoid A] {V : Subgroup G} [V.Normal] [Fintype (G ⧸ V)] {r : G ⧸ V → G} (hr : ∀ q, (r q : G ⧸ V) = q)
    (f : G → A) (h : ∀ x, ∀ v ∈ V, f (x * v) = f x) (a b : G) : ∑ q, f (a * r q * b) = ∑ q, f (r q) :=
  Fintype.sum_equiv ((Equiv.mulLeft (a : G ⧸ V)).trans (.mulRight (b : G ⧸ V))) _ _ fun q => by
    rw [← h _ _ (QuotientGroup.eq.1 (show ((a * r q * b : G) : G ⧸ V) = r (a * q * b) by simp [hr])), mul_inv_cancel_left]; rfl

theorem Sub.trace (sb : Sub L₁ L) {V : Subgroup L.U} (hV : ∀ u, u ∈ V ↔ u.1 ∈ L₁.U) (_ : V.Normal) (_ : Fintype (L.U ⧸ V)) {r : L.U ⧸ V → L.U}
    (hr : ∀ q, (r q : L.U ⧸ V) = q) {κ T : Ker K N R δ δ} (hκ : IsKer L₁ L₁ (top K N) κ) (closed : cob κ = 0)
    (conj : ∀ q t a a', L.σ (r q) * κ t (a * r q) (a' * r q) = κ t a a' * L.σ (r q)) (hT : ∀ t a a', T t a a' = ∑ q, L.σ (r q) * κ t a (a' * r q)) :
    (IsKer L L (top K N) T ∧ cob T = 0) ∧ ∀ f η, IsFund f → L.IsCo η → cob η = 0 → Op.cap (f L₁.U) κ η - Op.cap (f L.U) T η ∈ bd L₁ := by
  have σ (u) (m : u ∈ V) : L.σ u = L₁.σ ⟨u, (hV u).1 m⟩ := by
    obtain ⟨v, a, b⟩ := sb ⟨u, (hV u).1 m⟩; exact (congrArg L.σ (Subtype.ext a)).trans b.symm
  have right (u v) (m : u ∈ V) (n : v ∈ V) (t a a') : L.σ v * κ t (a * u) (a' * v) = κ t a a' * L.σ u := by rw [σ u m, σ v n]; exact hκ.right ⟨u, _⟩ ⟨v, _⟩ t a a'
  have inv (t a a' x v) (m : v ∈ V) : L.σ (x * v) * κ t a (a' * (x * v).1) = L.σ x * κ t a (a' * x) := by
    simpa [mul_assoc] using congrArg (L.σ x * ·) (right 1 v V.one_mem m t a (a' * x))
  have dec (u : L.U) : ∃ q, ∃ v ∈ V, r q * v = u := ⟨u, _, QuotientGroup.eq.1 (hr u), mul_inv_cancel_left ..⟩
  have cj (u : L.U) (t a a') : κ t a a' * L.σ u = L.σ u * κ t (a * u) (a' * u) := by
    obtain ⟨q, v, m, rfl⟩ := dec u
    rw [map_mul, ← mul_assoc, ← conj, mul_assoc, ← right v v m m]; simp only [mul_assoc, Subgroup.coe_mul]
  refine ⟨⟨⟨fun t n => ?_, fun t n => ?_, fun γ t a a' => ?_, fun u v t a a' => ?_⟩, ?_⟩, fun f η hf hη z => ?_⟩
  · funext a a'; simp [hT, hκ.deg t n]
  · funext a a'; simp [hT, hκ.rel t n]
  · simp only [hT, mul_assoc, hκ.left]
  · rw [hT, hT, ← sum_section hr (fun x => L.σ x * κ t a (a' * x)) (inv t a a') v u⁻¹, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_assoc _ _ (L.σ u), cj]
    simp only [← mul_assoc, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
  · funext t a a'
    have := congrFun₃ closed t a
    simp only [cob_apply, Pi.zero_apply] at this
    simp only [cob_apply, hT, Z.K.cob_sum, Z.K.cob_mul, this, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  obtain ⟨D, hD⟩ := IsCor.cap_hecke (L'' := L) (h := one L)
    ⟨isCor_one.compact, fun u₁ => by obtain ⟨u, a, b⟩ := sb u₁; rw [a, b]; exact isCor_one.eqv u⟩ hκ closed hf
  obtain ⟨m, e⟩ := hD η hη
  dsimp only at e
  rw [z, D.map_zero, add_zero, hecke_one hη] at e
  suffices T = fun t a a' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L₁.U, one L x.out⁻¹ * κ t a (a' * x.out) by rw [this]; exact ⟨_, m, e.symm⟩
  funext t a a'
  have eq (q) (u : L.U) : (QuotientGroup.mk (r q).1 : FiniteAdelicGeneralLinear₂ K N ⧸ L₁.U) = QuotientGroup.mk u.1 ↔ q = u := by
    rw [QuotientGroup.eq, ← Subgroup.coe_inv, ← Subgroup.coe_mul, ← hV, ← QuotientGroup.eq, hr]
  rw [hT, finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨fun q => QuotientGroup.mk (r q).1, fun _ _ e => ((eq _ _).1 e).trans (hr _)⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨⟨v, m⟩, e⟩ := QuotientGroup.mk_out_eq_mul L₁.U (r q).1
    lift v to L.U using sb.le m
    refine .trans ?_ (congrArg (fun x => one L x⁻¹ * κ t a (a' * x)) e.symm)
    beta_reduce
    rw [← Subgroup.coe_mul, ← Subgroup.coe_inv, one_mem, inv_inv, inv _ _ _ _ _ ((hV v).2 m)]
  · intro x n
    have m : x.out ∈ L.U := by_contra fun m => n (by simp [one, m])
    exact Finset.mem_map.2 ⟨_, Finset.mem_univ _, ((eq _ ⟨_, m⟩).2 rfl).trans x.out_eq⟩

theorem norm_iso {A B : Type} [NormedField A] [NormedField B] {e : A ≃+* B} (h : IsHomeomorph e) (x) : (‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (‖e x‖ = 1 ↔ ‖x‖ = 1) := by
  have lt (x) : ‖e x‖ < 1 ↔ ‖x‖ < 1 := by
    simp only [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, h.isInducing.tendsto_nhds_iff, Function.comp_def, map_pow, map_zero]
  have le : ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    by_cases n : x = 0
    · simp [n]
    · simpa [one_le_inv_iff₀, n] using (lt x⁻¹).not
  exact ⟨le, by simp only [eq_iff_le_not_lt, le, lt]⟩

end ArtinSoluble.L.Op.ZetaEigenvalues
