import GaussianModel.MaassForms.Variety.Axiomatic.Limits.Powers

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

open scoped NNReal
open Volume NefSum

section
variable {J : Type} {I : J → Type} {Ω : ∀ k, I k → Lin} [∀ k n, Tensor (Ω k n)] [∀ k n, Complete (Ω k n)] {ι : Type} [Fintype ι] [Nonempty ι]
  {S : Sequence Ω ι} {ξ : S.limit.Cl} {ξ' : ∀ k, (S.term k).Cl} {v η : ℝ}

namespace Sequence

inductive Terms (S : Sequence Ω ι) : S.limit.Cl → (∀ k, (S.term k).Cl) → Prop
  | cls {N : _} : S.Tame N → Terms S (S.limit.cls (glue N)) fun k => (S.term k).cls (N k)
  | add {ξ ξ' η η' : _} : Terms S ξ ξ' → Terms S η η' → Terms S (ξ + η) fun k => ξ' k + η' k
  | smul {ξ ξ' : _} {t : ℝ} : 0 ≤ t → Terms S ξ ξ' → Terms S (t • ξ) fun k => t • ξ' k

theorem Terms.sum {α : Type} {s : Finset α} {ξ : α → S.limit.Cl} {ξ' : α → ∀ k, (S.term k).Cl} (h : ∀ j ∈ s, S.Terms (ξ j) (ξ' j)) :
    S.Terms (∑ j ∈ s, ξ j) fun k => ∑ j ∈ s, ξ' j k := by
  induction s using Finset.cons_induction with
  | empty => simpa [show glue (Ω := Ω) 1 = 1 from rfl] using Terms.cls (S := S) (N := 1) ⟨0, by simp⟩
  | cons j s _ ih => simpa using (h j (by simp)).add (ih fun j m => h j (by simp [m]))

theorem terms_rulings (S : Sequence Ω ι) : S.Terms S.limit.rulings fun k => S.u k • (S.term k).rulings := by
  classical
  have F k : Boxes (S.term k) := Classical.ofNonempty
  have p k := (mul_pos (S.pos k) one_pos).le
  convert Terms.cls (S := S) ⟨1, .of_forall fun k => ⟨(F k).rational_cube (p k), fun i => by rw [(F k).deg_cube (p k), mul_comm]⟩⟩ using 2 with k
  exacts [(((S.boxes F).cls_cube zero_le_one).trans (one_smul ..)).symm, by rw [(F k).cls_cube (p k), mul_one]]

theorem Terms.bounded (h : S.Terms ξ ξ') : Nef ξ ∧ ∃ C, ∀ᶠ k in S.𝒱, Nef (ξ' k) ∧ ∀ i, (S.term k).degree i (ξ' k) ≤ C * S.u k := by
  induction h with
  | cls h => exact ⟨.cls _, h.imp fun C h => h.mono fun k h => ⟨.cls _, fun i => (degree_cls h.1 i).trans_le (h.2 i)⟩⟩
  | add _ _ x y =>
    obtain ⟨n, C, x⟩ := x; obtain ⟨n', C', y⟩ := y
    exact ⟨n.add n', C + C', (x.and y).mono fun k ⟨x, y⟩ => ⟨x.1.add y.1, fun i => by rw [map_add]; linarith [x.2 i, y.2 i]⟩⟩
  | @smul _ _ t p _ x =>
    obtain ⟨n, C, x⟩ := x
    exact ⟨n.smul p, t * C, x.mono fun k x => ⟨x.1.smul p, fun i => by grw [map_smul, smul_eq_mul, x.2 i, mul_assoc]⟩⟩

theorem Terms.vol_bounded (h : S.Terms ξ ξ') : ∃ C, ∀ᶠ k in S.𝒱, Nef (ξ' k) ∧ (S.term k).vol (ξ' k) ≤ C * S.u k ^ card ι :=
  let ⟨C, h⟩ := h.bounded.2
  ⟨C ^ card ι, h.mono fun k h => ⟨h.1, h.1.vol_le.trans (by
    rw [← mul_pow, ← Finset.card_univ, ← Finset.prod_const]; gcongr with i; exacts [fun i _ => h.1.degree_nonneg i, h.2 i])⟩⟩

def termOf (k : J) : NefSum S.limit →ₗ[ℝ≥0] (S.term k).Cl := Finsupp.linearCombination _ fun X => (S.term k).cls (X.1 ⟨k, ·⟩)

def HasTerms (ρ : NefSum S.limit) : Prop := ∀ X ∈ ρ.support, ∀ᶠ k in S.𝒱, (S.term k).Rational (X.1 ⟨k, ·⟩)

theorem HasTerms.single {X} (x : S.limit.Rational X) (h : ∀ᶠ k in S.𝒱, (S.term k).Rational (X ⟨k, ·⟩)) : HasTerms (of x) :=
  fun _ m => Finset.mem_singleton.1 (Finsupp.support_single_subset m) ▸ h

open Classical in
theorem HasTerms.add {ρ ρ' : NefSum S.limit} (h : HasTerms ρ) (h' : HasTerms ρ') : HasTerms (ρ + ρ') :=
  fun X m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (h X) (h' X)

theorem Terms.exists_sum (h : S.Terms ξ ξ') : ∃ ρ, toCl ρ = ξ ∧ (∀ k, termOf k ρ = ξ' k) ∧ HasTerms ρ := by
  induction h with
  | cls h => exact ⟨of h.rational, by simp, by simp [termOf], .single _ h.terms⟩
  | add _ _ x y =>
    obtain ⟨ρ, a, b, c⟩ := x; obtain ⟨ρ', a', b', c'⟩ := y
    exact ⟨ρ + ρ', by simp [a, a'], by simp [b, b'], c.add c'⟩
  | @smul _ _ t p _ x =>
    obtain ⟨ρ, a, b, c⟩ := x
    lift t to ℝ≥0 using p
    exact ⟨t • ρ, by rw [map_smul, a]; rfl, fun k => by rw [map_smul, b]; rfl, fun X m => c X (Finsupp.support_smul m)⟩

theorem HasTerms.power {ρ : NefSum S.limit} (r : HasTerms ρ) {t : ℝ} (p : 0 ≤ t) :
    ∃ N, glue N = ρ.power t ∧ ∀ᶠ k in S.𝒱, (S.term k).Rational (N k) ∧ (S.term k).cls (N k) ≤ t • termOf k ρ := by
  refine ⟨fun k => ∏ X ∈ ρ.support, (X.1 ⟨k, ·⟩) ^ ⌊t * ρ X⌋₊, by ext; simp [glue, NefSum.power], ?_⟩
  filter_upwards [(eventually_all_finset _).2 r] with k r
  rw [show termOf k ρ = ∑ X ∈ ρ.support, (ρ X : ℝ) • (S.term k).cls (X.1 ⟨k, ·⟩) from rfl]
  generalize ρ.support = s at r
  induction s using Finset.cons_induction with
  | empty => simp
  | cons X s _ ih =>
    have x := r X (by simp)
    obtain ⟨y, le⟩ := ih fun X m => r X (by simp [m])
    rw [Finset.prod_cons, Finset.sum_cons, cls_mul (x.pow _) y, cls_pow x, smul_add, ← mul_smul]
    exact ⟨(x.pow _).mul y, add_le_add (smul_le_smul_of_nonneg_right (Nat.floor_le (by positivity)) (Nef.cls _).nonneg) le⟩

theorem Terms.vol_le_of_ample (h : S.Terms ξ ξ') (p : 0 < η) (le : ∀ᶠ k in S.𝒱, (S.term k).vol (ξ' k + η • S.u k • (S.term k).rulings) ≤ v * S.u k ^ card ι) :
    S.limit.vol ξ ≤ v := by
  classical
  have F k : Boxes (S.term k) := Classical.ofNonempty
  obtain ⟨ρ, rfl, e, terms⟩ := h.exists_sum
  obtain ⟨C, nef⟩ := h.vol_bounded
  have nef := nef.mono fun k h => h.1.add (((S.term k).nef_rulings.smul (S.pos k).le).smul p.le)
  have q := half_pos p
  have r := (S.boxes F).rational_cube q.le
  have a : (S.boxes F).Ample (of r) := (S.boxes F).ample_of_covers q fun _ _ => by simpa using Covers.refl _
  have v0 : 0 ≤ v := let ⟨k, n, le⟩ := (nef.and le).exists; nonneg_of_mul_nonneg_left (n.vol_nonneg.trans le) (pow_pos (S.pos k) _)
  refine (ρ.nef.vol_mono (NefSum.nef (ρ + of r)) (by simpa using (Nef.cls _).nonneg)).trans
    ((RootLe.of_tendsto ((eventually_gt_atTop 0).mono fun t t0 => .scale t0 ?_) fun _ => theorem_18_6_3 (a.add ρ)).full_le Fintype.card_ne_zero v0 (min_self _).ge)
  obtain ⟨N, eq, h⟩ := (terms.add (.single r (.of_forall fun k => (F k).rational_cube (mul_pos (S.pos k) q).le))).power t0.le
  refine eq ▸ rootLe (h.mono fun _ h => h.1) (mul_pos t0 q) ?_
  filter_upwards [h, le, nef] with k h le nef
  have u := S.pos k
  refine ((nef_ample (.cls _) (by positivity)).vol_mono (nef.smul t0.le) ?_).trans (by grw [vol_smul, le]; exact le_of_eq (by ring))
  grw [h.2, map_add, e, show termOf k (of r) = (S.term k).cls ((F k).cube (S.u k * (η / 2))) from (Finsupp.linearCombination_single ..).trans (one_smul ..),
    (F k).cls_cube (by positivity)]
  exact le_of_eq (by module)

theorem Terms.vol_le (h : S.Terms ξ ξ') (le : ∀ ε > 0, ∀ᶠ k in S.𝒱, (S.term k).vol (ξ' k) ≤ (v + ε) * S.u k ^ card ι) : S.limit.vol ξ ≤ v := by
  obtain ⟨C, b⟩ := (h.add S.terms_rulings).vol_bounded
  obtain ⟨_, nef⟩ := h.vol_bounded
  refine ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun η => v + η + η * C) (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with η ⟨p, l⟩
  refine h.vol_le_of_ample p ?_
  filter_upwards [b, nef, le η p] with k b nef le
  linear_combination Limit.vol_add_smul_le nef.1 ((S.term k).nef_rulings.smul (S.pos k).le) p.le l + le + η * (b.2 + nef.1.vol_nonneg)

end Sequence
end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {X : ∀ n, Sys (Ω n)} {J : Type} {Λ : ℝ} {α : Type} {s : Finset α}

end
end Maass.Varieties.Printed.Limits
