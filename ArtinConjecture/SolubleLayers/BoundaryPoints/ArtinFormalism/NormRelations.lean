import ArtinConjecture.SolubleLayers.BoundaryPoints.SplitLineStep
noncomputable section
namespace ArtinSoluble.D.Artin
open Lines
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K K' : LimitField p} {T : Set (Place p)} {A : Type} [CommRing A] [Algebra (Qp p) A]
  {P F B B' : Finset (Marked p)} {q z : Marked p} {l : K.toSubgroup → ℤ_[p]} {γ : 𝔾 p}

theorem mem_lev {v} : v ∈ lev K T P ↔ v ∈ T ∨ ∃ q ∈ P, ∃ γ ∈ K, γ • v = q.w := by
  simp only [lev, Set.mem_union, Set.mem_iUnion, exists_prop]
  refine or_congr_right (exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩) <;>
    exact fun ⟨g, hg, e⟩ => ⟨g⁻¹, inv_mem hg, inv_smul_eq_iff.2 e.symm⟩

theorem down (e : ∀ T, lev K' T B' = lev K T B) (hz : z ∈ B') : ∃ q ∈ B, ∃ γ ∈ K, γ • z.w = q.w :=
  (mem_lev.1 ((e ∅).le (mem_lev.2 (.inr ⟨z, hz, 1, one_mem _, one_smul _ _⟩)))).resolve_left id

structure Ready (θ : Sys K A) (T : Set (Place p)) (P : Finset (Marked p)) (c : A) : Prop where
  norm : θ.NormRel T
  new : New K T P
  chart : HasChart K T P
  zero : ∀ q ∈ P, (θ.H q.w).eval 1 = 0
  cof : ∀ q ∈ P, θ.cof q = c

variable (A) in
def zA : ℤ_[p] →+* A := (algebraMap (Qp p) A).comp zq

def term (θ : Sys K A) (T : Set (Place p)) (F B : Finset (Marked p)) (c : A) (a : Marked p → ℤ_[p]) (J : Finset (Marked p)) : A :=
  zA A (∏ q ∈ J ∪ B, a q) * c ^ (F.card - J.card) * θ.raw T (J ∪ B)

structure Vals (l : K.toSubgroup → ℤ_[p]) (F B : Finset (Marked p)) (a s : Marked p → ℤ_[p]) : Prop where
  onF : ∀ q ∈ F, l (inK _ q.τ) = s q * a q ∧ l (inK _ q.φ) = -1
  onB : ∀ q ∈ B, l (inK _ q.τ) = a q ∧ l (inK _ q.φ) = 0

namespace Ready
variable {θ : Sys K A} {c : A} (h : Ready θ T (F ∪ B) c) (d : Disjoint F B) {a s : Marked p → ℤ_[p]}
include h d

theorem moment (hl : l ∈ Tame K (lev K T (F ∪ B))) (v : Vals l F B a s) (j) (hj : j ≤ (F ∪ B).card) :
    θ.m (lev K T (F ∪ B)) (1 * up l ^ j) =
      if j = (F ∪ B).card then j.factorial • ∑ J ∈ F.powerset, zA A (∏ q ∈ J, s q) * term θ T F B c a J else 0 := by
  obtain ⟨x, hx⟩ := h.chart.x
  rw [h.norm.moment h.new h.zero (one_mem _) hx h.chart hl (fun _ _ => ⟨rfl, rfl⟩) hj]
  refine if_congr .rfl (congrArg _ (Finset.sum_of_injOn (· ∪ B) (fun I hI J hJ e => ?_) (fun J hJ => ?_) (fun I hI n => ?_)
    fun J hJ => ?_).symm) rfl
  · simpa only [Finset.union_sdiff_cancel_right (d.mono_left (Finset.mem_powerset.1 hI)),
      Finset.union_sdiff_cancel_right (d.mono_left (Finset.mem_powerset.1 hJ))] using congrArg (· \ B) e
  · exact Finset.mem_powerset.2 (Finset.union_subset_union_left (Finset.mem_powerset.1 hJ))
  · obtain ⟨q, m, k⟩ := Finset.not_subset.1 fun k : B ⊆ I =>
      n ⟨I \ B, Finset.mem_powerset.2 (sdiff_le_iff'.2 (Finset.mem_powerset.1 hI)), Finset.sdiff_union_of_subset k⟩
    rw [Finset.prod_eq_zero (i := q) (s := _ \ I) (by simp [m, k]) (by simp [v.onB q m])]; simp
  rw [Finset.mem_powerset] at hJ
  have k := Finset.union_subset_union_left (t := B) hJ
  have e : (F ∪ B) \ (J ∪ B) = F \ J := by have := Finset.disjoint_left.1 d; clear * - this; grind
  rw [one_mul, ← h.norm.kuriharaNumber_eq_moment (h.new.mono k subset_rfl) (fun q m => h.zero q (k m)) (hx.mono k subset_rfl), e,
    Finset.prod_eq_pow_card (s := F \ J) (b := c) fun q m => by
      have m := Finset.sdiff_subset m; simp [v.onF q m, h.cof q (Finset.mem_union_left _ m)],
    Finset.card_sdiff_of_subset hJ, ← map_prod zq, term]
  simp only [Finset.prod_union (d.mono_left hJ)]
  rw [Finset.prod_congr rfl fun q m => (v.onF q (hJ m)).1, Finset.prod_congr rfl fun q m => (v.onB q m).1]
  simp only [Finset.prod_mul_distrib, zA, RingHom.comp_apply, Algebra.smul_def, map_mul]; ring

theorem single (hl : l ∈ Tame K (lev K T (F ∪ B))) (hz : z ∈ F) (v : Vals l F B a fun q => if q = z then 1 else 0) :
    θ.m (lev K T (F ∪ B)) (up l ^ (F ∪ B).card) = (F ∪ B).card.factorial * (term θ T F B c a ∅ + term θ T F B c a {z}) := by
  rw [← one_mul (_ ^ _), h.moment d hl v _ le_rfl, if_pos rfl, Finset.sum_eq_add_of_mem ∅ {z} (by simp) (by simpa) (by simp)]
  · simp [mul_add]
  intro J _ n
  obtain ⟨q, m, k⟩ := Finset.not_subset.1 (mt Finset.subset_singleton_iff.1 (not_or.2 n))
  rw [Finset.prod_eq_zero m (by simpa using k), map_zero, zero_mul]

end Ready

variable {θ' : Sys K' A} {c : A} (h' : Ready θ' T (F ∪ B') c) (d : Disjoint F B') (eF : ∀ T, lev K' T F = lev K T {q})
  (eB : ∀ T, lev K' T B' = lev K T B) (hq : q ∈ F) (hT : IsLevel K T) (normal : ∀ γ ∈ K, ∀ x ∈ K', γ * x * γ⁻¹ ∈ K')
  (hφ : ∀ z ∈ F ∪ B', ∀ w, w ∈ F ∪ B' ∨ w ∈ {q} ∪ B → ∀ δ : 𝔾 p, δ • z.w = w.w → δ * z.φ * δ⁻¹ = w.φ)
  (inv : ∀ γ ∈ K, ∀ c : K'.toSubgroup → K'.toSubgroup, (∀ g, (c g : 𝔾 p) = γ * g * γ⁻¹) →
    ∀ f ∈ Fn (Tame K' (lev K T ({q} ∪ B))), θ'.m (lev K T ({q} ∪ B)) (f ∘ c) = θ'.m (lev K T ({q} ∪ B)) f)
  (le : K'.toSubgroup ≤ K.toSubgroup)
include h' d eF eB hq hT normal hφ inv

end ArtinSoluble.D.Artin
