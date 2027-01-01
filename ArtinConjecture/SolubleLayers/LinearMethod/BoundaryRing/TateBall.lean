import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
import ArtinConjecture.SolubleLayers.Algebra.TateAlgebras.WeierstrassPreparation
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars.Tate
open TateAlg (Good)
variable {p : ℕ} [hp : Fact p.Prime] {ι G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C]
  [NormedAlgebra ℚ_[p] C] {f g : Chars G C → C} {X U : Set (Chars G C)} {r : ℝ}

def res (h : Approx U f) : tateAlg U := ⟨fun χ => f χ, Algebra.subset_adjoin ⟨f, h, fun _ => rfl⟩⟩

def pt (χ : U) : tateAlg U →ₐ[C] C := (Pi.evalAlgHom C _ χ).comp (tateAlg U).val

@[simp] theorem pt_res (h : Approx U f) (χ : U) : pt χ (res h) = f χ := rfl

theorem mem_iff (hU : Affinoid U) {f : U → C} : f ∈ tateAlg U ↔ ∃ F : Chars G C → C, Approx U F ∧ ∀ χ : U, f χ = F χ := by
  refine ⟨fun h => ?_, fun h => Algebra.subset_adjoin h⟩
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => exact ⟨_, .const c, fun _ => rfl⟩
  | add _ _ _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, e'⟩ := k; exact ⟨_, h.add k, by simp [e, e']⟩
  | mul _ _ _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, e'⟩ := k; exact ⟨_, h.mul hU k, by simp [e, e']⟩

theorem exists_res (hU : Affinoid U) (a : tateAlg U) : ∃ f, ∃ h : Approx U f, a = res h :=
  ((mem_iff hU).1 a.2).imp fun _ h => ⟨h.1, Subtype.ext (funext h.2)⟩

theorem of_dvd (hU : Affinoid U) {hf : Approx U f} {hg : Approx U g} (h : res hg ∣ res hf) :
    ∃ q : Chars G C → C, Approx U q ∧ ∀ χ ∈ U, f χ = g χ * q χ := by
  obtain ⟨q, h⟩ := h
  obtain ⟨q, hq, rfl⟩ := exists_res hU q
  exact ⟨q, hq, fun χ hχ => congrArg (pt ⟨χ, hχ⟩) h⟩

variable (C r) in
class IsRad : Prop where
  pos : 0 < r
  lt : r < 1
  ex : ∃ ϖ : C, ‖ϖ‖ = r

theorem isRad {ϖ : C} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) : IsRad C ‖ϖ‖ := ⟨norm_pos_iff.2 h0, h1, _, rfl⟩

variable [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
include hp

variable [IsMulTorsionFree G]

section Ball
variable [hr : IsRad C r]
local notation "𝔹" => ball C (Set.univ : Set G) r

variable (G C r) in
theorem aff : Affinoid 𝔹 := affinoid_ball hr.lt

variable (G C r) in
theorem main : Good (pt (U := 𝔹)) ∧ (∀ {ι : Type} [Finite ι] (f : ι → tateAlg 𝔹), ∃ χ, ∀ i ψ, ‖pt ψ (f i)‖ ≤ ‖pt χ (f i)‖) ∧
    ∀ f : tateAlg 𝔹, ∃ M : ℝ, ∀ δ > 0, ∀ (χ ψ : 𝔹), ∀ η ∈ ball C .univ δ, ψ.1 = χ.1 * η → ‖pt ψ f - pt χ f‖ ≤ M * δ := by
  obtain ⟨ϖ, hϖ⟩ := hr.ex
  have h0 : ϖ ≠ 0 := norm_pos_iff.1 (hr.pos.trans_eq hϖ.symm)
  letI := NontriviallyNormedField.ofNormNeOne ⟨ϖ, h0, hϖ.trans_ne hr.lt.ne⟩
  obtain ⟨n, g, hg⟩ := exists_torusBasis G
  have hU := aff G C r
  have bdd (f : tateAlg 𝔹) : ∃ M : ℝ, ∀ χ, ‖pt χ f‖ ≤ M := by
    obtain ⟨f, h, rfl⟩ := exists_res hU f
    exact (h.unif.bdd hU.unif).imp fun _ h χ => h _ χ.2
  refine (TateAlg.main (pt (U := 𝔹)) (fun i => res ((Approx.const ϖ⁻¹).mul hU ((Approx.apply (g i)).sub (.const 1))))
    (fun f h => Subtype.ext (funext h)) bdd (fun χ i => ?_) (fun t ht => ?_) (fun f ε hε => ?_) fun F hF => ?_).imp_right
    (And.imp_right fun H f => ?_)
  · rw [pt_res, norm_mul, norm_inv, hϖ]
    exact inv_mul_le_one_of_le₀ (χ.2 _ trivial) hr.pos.le
  · have le (i) : ‖ϖ * t i‖ ≤ r := (norm_mul_le_of_le hϖ.le (ht i)).trans_eq (mul_one r)
    obtain ⟨χ, h, -⟩ := hg.existsUnique _ fun i => (le i).trans_lt hr.lt
    exact ⟨⟨χ, (hg.mem_ball hr.pos.le).2 fun i => h i ▸ le i⟩, fun i => by simp [h, h0]⟩
  · obtain ⟨f, h, rfl⟩ := exists_res hU f
    obtain ⟨a, ha, k⟩ := (hg.approx_iff hr.pos hr.lt).1 h
    have fin := eventually_cofinite.1 (ha.eventually_le_const hε)
    refine ⟨∑ m ∈ fin.toFinset, .C (a m) * ∏ i, (.C ϖ * .X i) ^ m i, fun χ => ?_⟩
    suffices ‖f χ - ∑ m ∈ fin.toFinset, a m * mon g m χ.1‖ ≤ ε by rw [MvPolynomial.comp_aeval_apply]; simpa [h0, mon] using this
    rw [← (fin.toFinset.hasSum_iff_compl.1 (k _ χ.2)).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun m => le_trans ?_ (not_not.1 (mt fin.mem_toFinset.2 m.2))
    simp only [norm_mul, mon, norm_prod, norm_pow, ← Finset.prod_pow_eq_pow_sum]
    gcongr
    exact χ.2 _ trivial
  · obtain ⟨F, rfl⟩ := Subtype.val_injective.surjective_comp_right F
    refine ⟨res (f := F) (UnifLim.approx (.of_approx 1 fun ε hε => ?_)), fun _ => rfl⟩
    obtain ⟨f, k⟩ := hF ε hε
    obtain ⟨f, h, rfl⟩ := exists_res hU f
    exact ⟨f, h.unif, fun χ hχ => (k ⟨χ, hχ⟩).trans (one_mul ε).ge⟩
  · obtain ⟨M, hM⟩ := bdd f
    refine ⟨M * r⁻¹, fun δ hδ χ ψ η hη k => (H f M hM ψ χ _ (mul_pos (inv_pos.2 hr.pos) hδ) fun i => ?_).trans (mul_assoc _ _ _).ge⟩
    rw [pt_res, pt_res, k, ← mul_sub, sub_sub_sub_cancel_right, Chars.mul_apply, Units.val_mul, ← mul_sub_one, norm_mul, norm_mul,
      Chars.norm_eq_one, one_mul, norm_inv, hϖ]
    exact mul_le_mul_of_nonneg_left (hη _ trivial) (inv_pos.2 hr.pos).le

variable (G C r) in
theorem good : Good (pt (U := 𝔹)) := (main G C r).1

instance : IsDomain (tateAlg 𝔹) := (good G C r).domain
instance : IsNoetherianRing (tateAlg 𝔹) := (good G C r).noetherian
instance : UniqueFactorizationMonoid (tateAlg 𝔹) := (good G C r).ufd

variable (r) in
def form (c : G →₀ C) (k : C) : tateAlg 𝔹 := res ((hol_logForm p c).sub (.const k) _ (aff G C r))

variable {c c' : G →₀ C} {η η' : Chars G C}

end Ball

end ArtinSoluble.L.Chars.Tate
