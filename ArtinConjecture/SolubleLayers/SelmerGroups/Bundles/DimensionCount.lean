import ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module

section Linear

variable {κ V Y : Type} [Field κ] [AddCommGroup V] [Module κ V] [AddCommGroup Y] [Module κ Y]

theorem rank_nullity (C : Submodule κ V) [FiniteDimensional κ C] (f : V →ₗ[κ] Y) :
    finrank κ (C.map f) + finrank κ ↥(C ⊓ LinearMap.ker f) = finrank κ C := by
  rw [← (f ∘ₗ C.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq C, LinearMap.ker_comp, Submodule.map_comap_subtype]

theorem presents_equiv {A R I ν m n : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype n] {F : Families A R I ν}
    {D : Matrix m n R} {u} (P : Presents F D u) : Nonempty (LinearMap.ker D.mulVecLin ≃ₗ[R] F R) :=
  ⟨.ofBijective ((LinearMap.pi fun t => (u t).mulVecLin).restrict fun _ hx => (P R).mapsTo hx) (P R).bijective⟩

end Linear

variable {p : ℕ} [Fact p.Prime] {ι σ ν A κ : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype σ] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Algebra A κ] {K : LimitField p} {ρ : MatRep K.toSubgroup ν κ} {E : ImagQuad p} {S T Z Z₁ Z₂ : Set (Place p)}
  {Q : ι → Marked p} {ℓ e : ι → ν → κ} {q : Marked p} {h h' : K.toSubgroup → ν → κ}

theorem finiteDim (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S) {U} (hU : U ≤ ρ.cocycles A S) :
    FiniteDimensional κ U := by
  obtain ⟨m, n, D, u, -, P, -⟩ := hρ.exists_presents_Z1 (E.complex.mono hK) hS
  have : FiniteDimensional κ (ρ.cocycles A S) := (presents_equiv P).some.finiteDimensional
  exact Submodule.finiteDimensional_of_le hU

variable (κ) in
noncomputable def wt (ψ : ℤ_[p] →+* A) (q : Marked p) : κ := algebraMap A κ (ψ (Ring.inverse (q.w.tame q.τ)))

theorem isUnit_tame (hq : q.IsDeep K) (hu : q.w.I ≤ K) : IsUnit (q.w.tame q.τ) := by
  obtain ⟨τ, hτ, e⟩ := Place.tame_surjOn hq.moving.not_mem_pPlaces 1
  exact isUnit_of_dvd_one (e ▸ hq.isTau.2 τ ⟨hτ, hu hτ⟩)

theorem wt_ne_zero (ψ : ℤ_[p] →+* A) (hq : q.IsDeep K) (hu : q.w.I ≤ K) : wt κ ψ q ≠ 0 :=
  (((isUnit_tame hq hu).ringInverse.map ψ).map (algebraMap A κ)).ne_zero

theorem recip (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (hρ : ρ.IsRep A S) (hQ : IsNew K T Q)
    (hu : ∀ i, (Q i).w.I ≤ K) (hZ : S ⊆ Z₁ ∪ Z₂ ∪ primes K Q) (hh : h ∈ ρ.selmerCocyclesTrivialOn A S Z₁)
    (hh' : h' ∈ (ρ.tate A).selmerCocyclesTrivialOn A S Z₂) (ψ : ℤ_[p] →+* A) : ∑ i, wt κ ψ (Q i) * pair A ρ (Q i) h h' = 0 := by
  have : CA.IsCNL A := ⟨⟩
  have := Selmer.reciprocity hp (E.complex.mono hK) hS hρ hh.1 hh'.1 (isReps_iUnion hQ.inj)
    (τ := fun i => inK _ (Q i).τ) (φ := fun i => inK _ (Q i).φ)
    (fun i => by rw [coe_τ (hQ.deep i), coe_φ (hQ.deep i)]; exact hQ.deep i) hu
    (fun v hv => ((hZ hv.1).resolve_right hv.2).imp (by rintro a _ rfl; exact hh.2 _ a) (by rintro a _ rfl; exact hh'.2 _ a))
    ψ (fun i => Ring.inverse ((Q i).w.tame (Q i).τ)) 1 fun i => by
      rw [coe_τ (hQ.deep i)]; exact Ring.inverse_mul_cancel _ (isUnit_tame (hQ.deep i) (hu i))
  simpa only [Algebra.smul_def, wt, pair] using this

theorem finrank_localInv (hL : ρ.Lined A E S Z Q ℓ) (i : ι) : finrank κ (localInv ρ.lin (Q i).w) = 1 := by
  obtain ⟨e, he⟩ := (hL.line i).exists_fixed
  rw [localInv_line hL i he, finrank_span_singleton]
  rintro rfl; simp at he

theorem diff_eq (hL : ρ.Lined A E S Z Q ℓ) (h1 : Z₁ ⊆ S) : (S ∪ primes K Q) \ Z₁ = S \ Z₁ ∪ primes K Q := by
  rw [Set.union_diff_distrib]
  exact congrArg _ (sdiff_eq_left.2 (Set.disjoint_left.2 fun v a b => not_mem_of_primes hL.new hL.bal.level.stable a (h1 b)))

theorem finrank_relaxed (hL : ρ.Lined A E S Z Q ℓ) (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥)
    (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) : finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z) =
      finrank κ ((ρ.tate A).SelmerClasses A (S ∪ primes K Q) (S \ Z ∪ primes K Q)) + Fintype.card ι := by
  have : CA.IsCNL A := ⟨⟩
  choose e he using fun i => (hL.line i).exists_fixed
  have hd := diff_eq hL (hL.bal.upper.trans Set.diff_subset)
  have := Selmer.finrank_Sel_regular hL.odd (E := E) ⟨hL.bal.le, level hL.bal.level Q, hL.bal.stable, hL.bal.lower,
    hL.bal.upper.trans (Set.diff_subset_diff_left Set.subset_union_left)⟩ (hL.rep.mono Set.subset_union_left)
    (isReps_iUnion hL.new.inj) (fun v hv => ⟨hd.ge (.inr hv), fun a =>
      not_mem_of_primes hL.new hL.bal.level.stable hv (hL.bal.level.pPlaces_subset (E.P_subset a))⟩) reg
    fun v hv => reg' v ⟨hv.1.1.resolve_right hv.2, hv.1.2⟩
  rw [this, hd, Finset.sum_congr rfl fun i _ => finrank_localInv (lined_tate hL he) i]
  simp

theorem selmer_eq_bot_iff : ρ.SelmerClasses A S Z = ⊥ ↔ ρ.selmerCocyclesTrivialOn A S Z ≤ LinearMap.range (cobd ρ.lin) := by
  rw [SelmerClasses, classes, ← LinearMap.le_ker_iff_map, Submodule.ker_mkQ]

end ArtinSoluble.Bundle
