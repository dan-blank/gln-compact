import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic

namespace ArtinSoluble.MatRep
open Matrix Lines Charts

variable {p : ℕ} [Fact p.Prime] {A A' R R' ι ι' ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A']
  [IsAdicComplete (IsLocalRing.maximalIdeal A') A'] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ν] [DecidableEq ν]
  {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {S Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R} {e : ι → ν → R}

variable (A ρ Q ℓ e) in
structure IsDualLines : Prop where
  unram : ∀ i, (Q i).w.I ≤ K
  fixed : ∀ i, ρ (inK K (Q i).φ) *ᵥ e i = e i
  pair : ∀ i (ψ : ℤ_[p] →+* A), ψ ((Q i).w.tame (Q i).τ) • (ℓ i ⬝ᵥ e i) = 1

theorem _root_.ArtinSoluble.Lines.isUnit_tame {q : Marked p} (h : q.IsDeep K) (hu : q.w.I ≤ K) : IsUnit (q.w.tame q.τ) := by
  obtain ⟨t, ht, e⟩ := Place.tame_surjOn h.moving.not_mem_pPlaces 1
  exact isUnit_of_dvd_one (e ▸ h.isTau.2 t ⟨ht, hu ht⟩)

theorem tate_φ {q : Marked p} (h : q.IsDeep K) : ρ.tate A (inK K q.φ) = (ρ (inK K q.φ)⁻¹)ᵀ := by
  rw [tate_apply, epsChar_eq_one (mem_epsKer.1 (h.deep.2 ⟨φ_mem_D h, Subtype.prop _⟩))]; simp

namespace Lined

theorem τ_eq (h : ρ.Lined A E S Z Q ℓ) (i : ι) : ρ (inK K (Q i).τ) = 1 :=
  h.rep.unr _ (τ_mem_inertiaOff (h.new.deep i) (h.new.not_mem i))

theorem tate (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) : (ρ.tate A).Lined A E.star S (S \ Z) Q e := by
  refine ⟨h.odd, Selmer.balanced_compl h.bal, h.rep.tate h.bal.level.pPlaces_subset, h.new, fun i => ?_⟩
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) h.rep.p_mem
  have h1 := he.pair i ψ
  rw [Algebra.smul_def] at h1
  rw [tate_φ (h.new.deep i)]
  exact ((h.line i).smul (.of_mul_eq_one _ h1)).dual (by simp [← map_mul]) (by rwa [smul_dotProduct]) (he.fixed i)

theorem dual_dual (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) : (ρ.tate A).IsDualLines A Q e ℓ := by
  refine ⟨he.unram, fun i => ?_, fun i ψ => by rw [dotProduct_comm, he.pair]⟩
  have : ℓ i ᵥ* ρ (inK K (Q i).φ) = ℓ i := by simpa using (h.line i).vecMul_φ
  rw [tate_φ (h.new.deep i), mulVec_transpose]
  conv_lhs => rw [← this, vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one]

theorem apply_τ (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) {T} {k : K.toSubgroup → ν → R}
    (hk : k ∈ ρ.cocycles A T) (ψ : ℤ_[p] →+* A) (i : ι) :
    k (inK K (Q i).τ) = sf K Q ℓ k (.inl i) • ψ ((Q i).w.tame (Q i).τ) • e i := by
  refine (h.line i).isBlock.fixed_ext ?_ (by simp [he.fixed]) (by simp only [dotProductBilin_apply_apply, dotProduct_smul, he.pair]; simp)
  simpa [h.τ_eq, sub_eq_zero] using (Lines.rel hk (h.new.deep i)).symm

theorem reciprocity (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) {Z₁ Z₂ : Set (Place p)} (hZ : S ⊆ Z₁ ∪ Z₂)
    {v v' : ι ⊕ ι → R} (hv : v ∈ ρ.lineSpace A S Z₁ Q ℓ) (hv' : v' ∈ (ρ.tate A).lineSpace A S Z₂ Q e) :
    ∑ i, (v (.inl i) * v' (.inr i) - v (.inr i) * v' (.inl i)) = 0 := by
  obtain ⟨k, hk, rfl⟩ := hv
  obtain ⟨k', hk', rfl⟩ := hv'
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) h.rep.p_mem
  have : CA.IsCNL A := {}
  have hd := h.new.deep
  choose c hc using fun i => (isUnit_tame (hd i) (he.unram i)).exists_left_inv
  rw [← Selmer.reciprocity h.odd (E.complex.mono h.bal.le) (balanced_relaxed h.bal Q).level
    (h.rep.mono Set.subset_union_left) hk.1 hk'.1 h.new.isReps (τ := fun i => inK K (Q i).τ) (φ := fun i => inK K (Q i).φ)
    (fun i => by rw [coe_τ (hd i), coe_φ (hd i)]; exact hd i) he.unram
    (fun v hv => (hZ (hv.1.resolve_right hv.2)).imp (fun a z hz => hk.2 z (hz ▸ a)) fun a z hz => hk'.2 z (hz ▸ a))
    ψ c 1 fun i => by rw [coe_τ (hd i), hc]]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (fun x => algebraMap A R (ψ x)) (hc i)
  rw [(h.tate he).τ_eq, h.apply_τ he hk.1 ψ, (h.tate he).apply_τ (h.dual_dual he) hk'.1 ψ]
  simp only [mulVec_smul, (h.dual_dual he).fixed, one_mulVec, smul_dotProduct, dotProduct_smul, sf_inr_eq_dotProduct,
    dotProduct_comm _ (ℓ i), smul_eq_mul]
  simp only [Algebra.smul_def, map_mul, map_one] at h1 ⊢
  grind

end Lined

end ArtinSoluble.MatRep
