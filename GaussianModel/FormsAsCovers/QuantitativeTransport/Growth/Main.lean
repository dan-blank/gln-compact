import GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.UnitPowers
import GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Denominator
import GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.ConstantExtension
import GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Defs

noncomputable section
namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Growth Set Filter Topology
open Submodule (span subset_span span_le)
open UltraPower (diag)
open Grand.Toric (seg)
open scoped Pointwise

section
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {Λ : ℝ} {V : Set F}

theorem exists_terms {y : ℕ → F} {x} (m : x ∈ span (UltraPower K late)ᵐᵒᵖ (diag late '' V) ⊔ ideal _ (UltraPower.mk late y)) :
    ∃ z : ℕ → F, .mk late z = x ∧ ∀ i, z i ∈ span Kᵐᵒᵖ (V ∪ ideal K (y i)) := by
  rw [← (ideal _ _).span_eq, ← Submodule.span_union] at m
  induction m using Submodule.span_induction with
  | mem x m =>
    obtain ⟨s, m, rfl⟩ | ⟨c, rfl⟩ := m
    · exact ⟨fun _ => s, rfl, fun _ => subset_span (.inl m)⟩
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
    exact ⟨y * c, map_mul .., fun i => subset_span (.inr ⟨c i, rfl⟩)⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨z, rfl, a⟩ := a; obtain ⟨w, rfl, b⟩ := b; exact ⟨z + w, map_add .., fun i => add_mem (a i) (b i)⟩
  | smul c _ _ a =>
    obtain ⟨z, rfl, a⟩ := a
    obtain ⟨b, e⟩ := UltraPower.mk_surjective late c.unop
    exact ⟨_, by rw [smul_eq, ← e, emb_mk, ← map_mul]; rfl, fun i => Submodule.smul_mem _ (.op (b i)) (a i)⟩

theorem excess_diag_eq (f : V.Finite) (p : 0 < Λ) : excess (UltraPower K late) Λ (diag late '' V) ∅ = excess K Λ V ∅ := by
  refine (excess_image_le (diag late).toRingHom (diag late).toRingHom (fun a => (emb_mk fun _ => a).symm) V ∅).trans_eq' (by rw [image_empty]; rfl) |>.antisymm
    (le_excess fun y r r0 h => ?_)
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
  rw [Submodule.span_empty, bot_sup_eq] at h
  have key : ∀ c > 0, Rk (span (UltraPower K late)ᵐᵒᵖ (diag late '' V)) (ideal _ (UltraPower.mk late y)) ≠ ⊤ → ∀ᶠ i in late,
      excess K Λ V (ideal K (y i)) ≤ (Rk (span (UltraPower K late)ᵐᵒᵖ (diag late '' V)) (ideal _ (UltraPower.mk late y))).toReal / Λ + c := by
    clear h
    induction V, f using Finite.induction_on with
    | empty => exact fun c z _ => .of_forall fun _ => (excess_eq_zero (empty_subset _)).trans_le (by positivity)
    | @insert s V _ _ ih =>
      intro c z fin
      rw [image_insert_eq, Submodule.span_insert, sup_comm, Rk.sup_left] at fin ⊢
      obtain ⟨f, g⟩ := ENNReal.add_ne_top.1 fin
      obtain ⟨a, small, m⟩ := exists_of_Rk_lt ((ENNReal.lt_ofReal_iff_toReal_lt g).2 (lt_add_of_pos_right _ (mul_pos p (half_pos z))))
      obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late a
      obtain ⟨t, e, m⟩ := exists_terms m
      have lim := ((UltraPower.tendsto_rank late a).div_const Λ).add ((UltraPower.mk_eq_mk late (x := (fun _ => s) - (fun _ => s) * fun i => emb K F (a i)) (y := t)).1
        (by rw [e, smul_eq, MulOpposite.unop_op, emb_mk, map_sub, map_mul]; rfl))
      filter_upwards [ih _ (half_pos z) f, lim.eventually_le_const ((add_zero _).trans_lt (div_lt_div_of_pos_right small p))] with i old new
      grw [← union_singleton, excess_union_le, old, (excess_le (by positivity) ?_).trans new, ENNReal.toReal_add f g]
      · exact le_of_eq (by field_simp; ring)
      rw [mul_div_cancel₀ _ p.ne']
      exact Rk_span_le_norm (Submodule.mem_sup.2 ⟨_, m i, _, dvd_rfl, by simp⟩)
  refine le_of_forall_pos_le_add fun c z => ge_of_tendsto (((UltraPower.tendsto_rank late y).const_add r).add_const c) ?_
  filter_upwards [key c z (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)] with i le
  grw [excess_triangle V (ideal K (y i)), le, excess_le_norm (y := y i) fun _ => Submodule.mem_sup_right, ENNReal.toReal_le_of_le_ofReal (by positivity) h,
    mul_div_cancel_left₀ _ p.ne', add_right_comm]

end

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {D Q : Val E → ℝ} {δ ε : ℝ} {φ : E} {N : Set X.F}

variable (X) in
@[simps] def sections (D : Val E → ℝ) (z : 0 ≤ D) (φ : E) : Match.Sections (UltraPower K late) X.Lim where
  sec n := X.𝒜 (n • D)
  const n a := X.𝒜_mono (nsmul_nonneg z n) (X.const_mem a)
  mul a b := add_nsmul D .. ▸ X.mul_mem a b
  copy g _ _ := X.copy_mem g
  ξ := X.unit φ

theorem isMove_of_narrow {z} : Narrow X.toPads D δ N → ∃ b, (sections X D z φ).IsMove δ (diag late '' N) b := by
  rintro ⟨σ, y, u, small, h⟩
  have : ∀ f ∈ diag late '' N, ∃ b ∈ X.𝒜 (1 • D), y ∣ od σ * ev f - b := forall_mem_image.2 fun s m => by rw [one_nsmul, ← (commute_evenEmbedding_oddEmbedding ..).eq]; exact h s m
  choose! b h using this
  exact ⟨b, od σ, y, u.map od, small, h⟩

theorem eventually_isMove (z φ) (ab : Ring.Absorbs X (D - Q)) (pos : 0 < δ) : ∀ᶠ N in X.sections Q, ∃ b, (sections X D z φ).IsMove δ (diag late '' N) b :=
  let ⟨_, p, le⟩ := ab
  (X.axioms.eventually_move Q p pos).mono fun _ h => isMove_of_narrow ((Narrow.of_moves h).mono (le_sub_iff_add_le'.1 le) le_rfl)

theorem eventually_copies (k : ℕ) {U} (u : U ∈ X.sections Q) : ∀ᶠ N in X.sections Q, ∀ g : Fin k → 𝔖, (⋃ i, (g i • ·) '' N) ∈ U := by
  induction k generalizing U with
  | zero => exact (X.eventually_span u).mono fun _ h _ => h 1 _ (by simp) (by simp)
  | succ k ih =>
    obtain ⟨V, v, sub⟩ := mem_prod_self_iff.1 (X.tendsto_union u)
    filter_upwards [ih v, X.eventually_span v, X.eventually_finite Q] with N a b f g
    rw [iUnion_fin_add_one_eq_iUnion_succ]
    exact sub (mk_mem_prod (b (g 0)⁻¹ _ (f.image (g 0 • ·)) (by simp only [image_image, inv_smul_smul, image_id', subset_span])) (a (g ·.succ)))

variable (X) in
def scaled (φ : E) (n p : ℕ) : Val E → ℝ := (n : ℝ)⁻¹ • (X.H + seg (p • φ))

theorem edges_smul {r} {q : ℚ} (p : 0 ≤ (q : ℝ)) : Edges r D → Edges r ((q : ℝ) • D) := by
  have e (φ : E) : seg (q • φ) = (q : ℝ) • seg φ := by ext G; simp [seg, map_rat_smul, Rat.smul_def, mul_max_of_nonneg _ _ p]
  exact fun ⟨φ, a, b, c⟩ => ⟨(q • φ ·), fun j => by grw [e, a], smul_nonneg p b, by simp only [e, ← Finset.smul_sum]; gcongr⟩

end FormsAsCovers.Rate
