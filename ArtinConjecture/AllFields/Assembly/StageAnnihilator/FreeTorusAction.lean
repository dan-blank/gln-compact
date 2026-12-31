import ArtinConjecture.AllFields.Assembly.StageAnnihilator.TorusModule
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.Specialisation
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]

structure IsFrame (θ : GLa K N → TorusQuotient₂ N S A) : Prop where
  lc : IsLocallyConstant θ
  mul : ∀ {h t}, IsBorelWithTorusPart S h t → ∀ g, θ (g * h) = θ g * tq S A t

variable {B V : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V] {χ : Chars K N Λ}
  (X : SchwartzModule₂ S A χ B V) {θ : GLa K N → TorusQuotient₂ N S A} (hθ : IsFrame θ)
namespace SchwartzModule₂
include hθ in
theorem bounded (v : V) : ∃ s : Finset (TorusQuotient₂ N S A), ∀ g, X.ι v g ≠ 0 → θ g ∈ s := by
  obtain ⟨-, -, C, hC, d⟩ := mem_ind.1 (X.mem v)
  refine ⟨(finite_image hθ.lc hC).toFinset, fun g hg => ?_⟩
  obtain ⟨h, t, H, e, m⟩ := d g hg
  exact (Set.Finite.mem_toFinset _).2 ⟨_, m, by rw [hθ.mul H, e, mul_one]⟩

include hθ in
theorem graded : ∃ gr : V →ₗ[Λ] TorusQuotient₂ N S A →₀ V, Graded X.τ gr ∧ ∀ v e g, X.ι (gr v e) g = if θ g = e then X.ι v g else 0 := by
  have this (v e) : ∃ w, X.ι w = fun g => if θ g = e then X.ι v g else 0 := by
    obtain ⟨a, b, C, hC, d⟩ := mem_ind.1 (X.mem v)
    refine X.range.2 (mem_ind.2 ⟨hθ.lc.comp₂ a fun x y => if x = e then y else 0, fun h t H q g => ?_, C, hC,
      fun g hg => d g fun z => hg (by simp [z])⟩)
    simp only [hθ.mul H, q, mul_one, smul_ite, b h t H q, smul_zero]
  choose c hc using this
  obtain ⟨gr, hg⟩ := exists_cod (ι := (Finsupp.lcoeFun : (TorusQuotient₂ N S A →₀ V) →ₗ[Λ] _)) DFunLike.coe_injective
    (⟨⟨c, fun _ _ => funext fun _ => X.inj (funext fun _ => by simp [hc, ite_add_zero])⟩,
      fun _ _ => funext fun _ => X.inj (funext fun _ => by simp [hc])⟩ : V →ₗ[Λ] TorusQuotient₂ N S A → V) fun v => by
    obtain ⟨s, hs⟩ := X.bounded hθ v
    refine ⟨.onFinset s (c v) fun e => Not.imp_symm fun he => X.inj (funext fun g => ?_), rfl⟩
    rw [hc, map_zero]
    exact ite_eq_right_iff.2 fun z => not_not.1 fun n => he (z ▸ hs g n)
  have hg (v e g) : X.ι (gr v e) g = if θ g = e then X.ι v g else 0 := by
    rw [show gr v e = c v e from congrFun (hg v) e, hc]
  refine ⟨gr, ⟨fun v => X.inj (funext fun g => ?_), fun a v e => X.inj (funext fun g => ?_)⟩, hg⟩
  · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single (θ g) (fun e _ h => by rw [hg, if_neg h.symm])
      fun h => by rw [Finsupp.notMem_support_iff.1 h, map_zero]; rfl, hg, if_pos rfl]
  · obtain ⟨t, rfl⟩ := inv_surjective.comp torusQuotient_surjective a
    simp only [comp_apply, hg, X.τ_apply (borel_dia t), hθ.mul (borel_dia t), eq_inv_mul_iff_mul_eq, mul_comm (θ g), mul_ite, mul_zero]

variable {Λ' : Type} [CommRing Λ'] (π : Λ →+* Λ') (ψ : TorusQuotient₂ N S A →* Λ') {χ' : Chars K N Λ'}

def term (v : V) (g : GLa K N) (x : TorusQuotient₂ N S A) : Λ' := ψ x * π (X.ι (X.τ x⁻¹ • v) g)

variable {π ψ}
theorem of_term_ne {v g x} (h : X.term π ψ v g x ≠ 0) : ∃ t, tq S A t = x ∧ X.ι v (g * torusDiagonalEmbedding S t) ≠ 0 := by
  obtain ⟨t, rfl⟩ := torusQuotient_surjective x
  exact ⟨t, rfl, fun e => h (by simp [term, X.τ_apply (borel_dia t), e])⟩

theorem sum_term_smul (v g y) : ∑ᶠ x, X.term π ψ (X.τ y • v) g x = ψ y * ∑ᶠ x, X.term π ψ v g x := by
  rw [← finsum_comp_equiv (Equiv.mulLeft y)]
  refine Eq.trans (finsum_congr fun x => ?_) ((AddMonoidHom.mulLeft (ψ y)).map_finsum_of_injective ((Group.isUnit y).map ψ).mul_right_injective _).symm
  simp only [term, Equiv.coe_mulLeft, smul_smul, ← X.τ.map_mul, mul_inv_rev, inv_mul_cancel_right, ψ.map_mul]
  exact mul_assoc _ _ _

include hθ
variable (hψ : ∀ t, psi S χ' t = ψ (tq S A t) * π (psi S χ t))
variable [Finite Λ] {a : V →ₛₗ[π] (χ'.on S fun _ => ⊤).ind Λ'} (ha : ∀ v g, (a v).1 g = ∑ᶠ x, X.term π ψ v g x)
include ha

include hψ in
theorem univ : Univ X.τ ψ a := by
  obtain ⟨gr, G, hg⟩ := X.graded hθ
  have eqv (x v) : a (X.τ x • v) = ψ x • a v := Subtype.ext (funext fun g => by rw [ha, sum_term_smul, ← ha]; rfl)
  have one (v g) (e : θ g = 1) : (a (gr v 1)).1 g = π (X.ι v g) := by
    rw [ha, finsum_eq_single _ 1 fun x hx => not_not.1 fun n => ?_]
    · simp [term, hg, e]
    · obtain ⟨t, rfl, h⟩ := X.of_term_ne n
      exact h (by rw [hg, hθ.mul (borel_dia t), e, one_mul, if_neg hx])
  have span (P : Submodule Λ' ((χ'.on S fun _ => ⊤).ind Λ')) (hP : ∀ v, a (gr v 1) ∈ P) (q) : q ∈ P := by
    let _ := π.toAlgebra
    choose s hs using torusQuotient_surjective (N := N) (S := S) (A := A)
    obtain ⟨p, b, C, hC, d⟩ := mem_ind.1 q.2
    have : (fun g => if θ g = 1 then q.1 g else 0) ∈ (χ.on S A).ind Λ' := by
      refine mem_ind.2 ⟨hθ.lc.comp₂ p fun x y => if x = 1 then y else 0, fun h t H e g => ?_, _,
        hC.image (continuous_id.mul (hθ.lc.comp fun x => torusDiagonalEmbedding S (s x⁻¹)).continuous), fun g n => ?_⟩
      · rw [hθ.mul H, ← b h t H (torusQuotient_top _) g, hψ, e, map_one, one_mul, mul_one, smul_ite, smul_zero]; rfl
      · obtain ⟨e, n⟩ := ite_ne_right_iff.1 n
        obtain ⟨h, t, H, -, m⟩ := d g n
        exact ⟨_, _, isBorelAt_mul H (borel_dia (s (θ (g * h))⁻¹)), by rw [map_mul, hs, hθ.mul H, e, one_mul, mul_inv_cancel], _, m, mul_assoc _ _ _⟩
    obtain ⟨n, f, y, e⟩ := exists_sum this
    choose v hv using fun i => X.range.2 (f i).2
    obtain ⟨r, m, hr⟩ : ∃ r ∈ P, ∀ g, θ g = 1 → r.1 g = q.1 g := by
      refine ⟨∑ i, (if θ (y i) = 1 then q.1 (y i) else 0) • a (gr (v i) 1), P.sum_mem fun i _ => P.smul_mem _ (hP _), fun g z => ?_⟩
      refine Eq.trans ?_ ((e g).symm.trans (if_pos z))
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, Pi.smul_apply, one _ _ z, hv]; exact mul_comm _ _
    suffices r = q from this ▸ m
    refine Subtype.ext (funext fun g => ?_)
    have H := borel_dia (S := S) (s (θ g)⁻¹)
    rw [← b _ _ H (torusQuotient_top _) g, ← (mem_ind.1 r.2).2.1 _ _ H (torusQuotient_top _) g, hr _ (by rw [hθ.mul H, hs, mul_inv_cancel])]
  refine ⟨eqv, fun P hP => span P fun _ => hP _, fun M _ _ u hu => ?_⟩
  obtain ⟨l, hl⟩ := exists_factor (a := Finsupp.linearCombination Λ' fun v => a (gr v 1))
    (span (LinearMap.range (Finsupp.linearCombination Λ' fun v => a (gr v 1))) fun v => ⟨.single v 1, by simp⟩) (Finsupp.linearCombination Λ' fun v => u (gr v 1)) fun c hc => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort] at hc ⊢
    have z (g) : ∑ v : c.support, c v * π (X.ι (gr v 1) g) = 0 := by
      by_cases e : θ g = 1
      · simpa [hg, e, one _ _ e] using congrFun (congrArg Subtype.val hc) g
      · simp [hg, e]
    obtain ⟨n, f, y, e⟩ := exists_sum_pi fun v : c.support => X.e (gr v 1)
    have e (v : c.support) : u (gr v 1) = u (∑ i, X.ι (gr v 1) (y i) • X.e.symm (f i)) :=
      congrArg u (X.e.injective (by simp only [map_sum, map_smul, X.e.apply_symm_apply]; exact e v))
    simp only [e, map_sum, u.map_smulₛₗ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z, zero_smul, Finset.sum_const_zero]
  refine ⟨l, fun v => ?_⟩
  rw [← G.sum v, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := G.eqv e (X.τ e⁻¹ • v) 1
  rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, mul_one] at this
  rw [this, eqv, hu]
  simpa using hl (.single (X.τ e⁻¹ • v) (ψ e))

end SchwartzModule₂
end ArtinAllFields.Top.StageAnnihilator
