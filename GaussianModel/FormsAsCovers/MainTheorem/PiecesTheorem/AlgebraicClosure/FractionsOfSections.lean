import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.Monomials
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSequenceFields
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SymmetricSections
import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass QuaternionForms Grand Grand.Variety FormsAsCovers.Powers Filter Topology
open Grand.Volume (Exact Rep sp)
open Grand.Toric (points)
open OpHom (ofFEmb)
open Submodule (span)
open scoped Pointwise Grand.Volume

theorem exists_tens {F : Type} [OpField F] {S T : Finset F} (h : Volume.Sep S T) : ∃ g : 𝔖, (∀ s ∈ S, g • s = ev s) ∧ ∀ t ∈ T, g • t = od t := by
  obtain ⟨⟨u, e⟩, v, o⟩ := And.intro (exists_move_on TestsBoundedBy.even S.countable_toSet) (exists_move_on TestsBoundedBy.odd T.countable_toSet)
  obtain ⟨g, a, b⟩ := Apart.exists_glue (x := ((↑) : S → F)) (y := ((↑) : T → F)) (g := u) (h := v)
    (pi_apart.2 fun s => (pi_apart.2 fun t : T => (h s s.2 t t.2).symm).symm)
    (pi_apart.2 fun s => (pi_apart.2 fun t => by simpa only [Pi.smul_apply, ← e s s.2, ← o t t.2] using! (evenEmbedding_apart_oddEmbedding s.1 t.1).symm).symm)
  exact ⟨g, fun s m => (congrFun a ⟨s, m⟩).trans (e s m).symm, fun s m => (congrFun b ⟨s, m⟩).trans (o s m).symm⟩

variable {L : Lin} [World L] [Arith L] {F : CoverField L} (𝓜 : F.Moderate) {𝓣 : F.Two} {d : ℕ} {P : Type} [FormsAsCovers.Graph.Meets d P] {W : Counted P} (H : W.Holds 𝓣) {ε : ℝ}

def bothPoles {V : Submodule ℚ W.E} (m : ∀ j, H.half j ∈ V) (G : Val V) : ℝ := ∑ j, max (G ⟨_, m j⟩) 0

theorem eventually_below {t : ℚ} {N} (p : 0 < t) (b : (𝓣.isUnits_sq.monos (𝓜.sqStable 𝓣)).Below N (t • points halves)) :
    ∀ᶠ A in W.models, ∀ n (m : ∀ j, H.half j ∈ (A.piece n).V),
      Tendsto (fun i => H.hom '' N i) late ((A.piece n).chart.variety.sections ((t : ℝ) • bothPoles H m)) := by
  choose ι _ r a T g mono good using fun k : ℕ => exists_monomials 𝓜 𝓣 p b (Nat.one_div_pos_of_nat (n := k))
  have quot k i := W.eventually_quot (ψ := H.exp (r k i)) (a := fun n => ofFEmb H.emb (a k i n)) (let ⟨_, x, e⟩ := (mono k i).2; e ▸ H.mono x)
  filter_upwards [eventually_countable_forall.2 fun k => eventually_all.2 (quot k), H.eventually_tiny (Set.countable_range fun x : ℕ × ℕ => (T x.1 x.2 : Set (Op F.Sq)))]
    with A quot narrow n m U u
  set X := (A.piece n).chart.variety
  let exp : (Fin 2 → ℚ) →+ (A.piece n).V := H.exp.codRestrict _ fun r => by
    rw [show r = ∑ j, (-r j) • -Pi.single j 1 by ext j; fin_cases j <;> simp, map_sum]
    exact sum_mem fun j _ => by rw [map_rat_smul, map_neg]; exact Submodule.smul_mem _ _ (m j)
  have monomial k i {V} (v : V ∈ X.sections ((t : ℝ) • bothPoles H m)) : ∀ᶠ l in late, {H.hom (a k i l)} ∈ V := by
    rw [← add_zero (_ • _)] at v
    obtain ⟨V', v', mul⟩ := Near.Diagonal.eventually_lmul X v
    filter_upwards [(quot k i n (exp _).2).eventually mul] with l h
    have := h (X.x_mem_sections (φ := exp (r k i)) (fun G => (le_halves ((mem_halves p).1 (mono k i).1) (G.comp exp)).trans_eq
      (congrArg ((t : ℝ) * ·) (Finset.sum_congr rfl fun j _ => congrArg (max · 0) (congrArg G (Subtype.ext (map_neg H.exp _) : exp (-Pi.single j 1) = ⟨_, m j⟩))))) v')
    rw [Set.image_singleton] at this
    refine Set.mem_of_eq_of_mem (congrArg _ ?_) this
    rw [show X.x _ = W.x (H.exp (r k i)) from (A.piece n).x _, ← mul_assoc (W.x _), ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]; rfl
  obtain ⟨ε, ε0, V, v, W', w, cancel⟩ := Near.Diagonal.exists_cancel X u
  obtain ⟨_, z, near⟩ := Near.Diagonal.eventually_near X w
  rw [← add_zero (_ • _)] at near
  obtain ⟨V₁, v₁, V₂, v₂, mul⟩ := mem_prod_iff.1 (X.tendsto_tens near)
  obtain ⟨k₀, tiny⟩ := narrow n _ (inter_mem v v₂)
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt (lt_min ε0 (Nat.one_div_pos_of_nat (n := k₀)))
  obtain ⟨V₃, v₃, range⟩ := Near.Diagonal.eventually_range X v₁ (Fintype.card (ι k))
  rw [mem_map]
  filter_upwards [good k, eventually_all.2 fun i => monomial k i v₃] with l ⟨⟨Z, S, row⟩, sep, σ, mem, y, small, den⟩ all
  replace tiny := tiny _ ⟨(k, l), rfl⟩ ⟨Z, S, row.1, row.2.1, row.2.2.1, row.2.2.2.trans (lt.le.trans inf_le_right)⟩
  have push {M x} (m : x ∈ sp (Op F.sqConsts.lin) M) : H.hom x ∈ span W.Kᵐᵒᵖ (H.hom '' M) := by
    simpa [sp] using map_mem_span_image₂ H.consts.toRingHom H.hom.toRingHom H.hom_const m
  replace range : H.hom '' Finset.image (a k · l) .univ ∈ V₁ := by
    convert range fun j => all ((Fintype.equivFin _).symm j)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp']
    exact ((Fintype.equivFin (ι k)).symm.surjective.range_comp fun i => H.hom (a k i l)).symm
  obtain ⟨π, left, right⟩ := exists_tens (sep_image H.hom sep)
  refine cancel _ tiny.1 (H.hom '' ↑(Finset.image (a k · l) .univ * T k l)) (mul (Set.mk_mem_prod range tiny.2) π (y := 0) (Set.toFinite _) (by simpa using z.le) ?_)
    _ (push mem) (g k l) (y := H.hom y) (Set.toFinite _) (by rw [OpHom.rank_map, isUnit_iff_rank.1 den.unit]; linarith)
    ((H.hom.rank_map y).trans_le (small.trans (lt.le.trans inf_le_left))) ?_
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨x, i, y, j, rfl⟩ := Finset.mem_mul.1 m
    rw [map_mul, smul_mul', left _ (Finset.mem_image_of_mem _ i), right _ (Finset.mem_image_of_mem _ j)]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mul_mem_mul ⟨_, ⟨x, i, rfl⟩, rfl⟩ ⟨_, ⟨y, j, rfl⟩, rfl⟩))
  · rintro _ ⟨s, m, rfl⟩
    replace m := Finset.smul_mem_smul_finset (a := g k l) m
    obtain ⟨x, i, e⟩ := den.mem _ m
    rw [← map_smul, ← map_mul, ← (sep_single.1 (sep_mono den.sep (Finset.singleton_subset_iff.2 m) le_rfl)).commute.eq]
    exact Submodule.mem_sup.2 ⟨_, push i, _, map_dvd H.hom e, by rw [← map_add, add_sub_cancel]⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω}

theorem Divides.exists_fraction {S V : Finset (Op F.Sq)} (h : IsGeneric k σ) {x} (m : x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' S)) : Divides F.sqConsts ε S V V →
    ∃ (g : 𝔖) (a b : Op Ω), (∀ c ∈ [a, b], g • c ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' V)) ∧ IsUnit b ∧ x ⫫ b ∧ ‖x * b - a‖ ≤ ε := by
  rintro ⟨τ, mem, y, small, den⟩
  obtain ⟨f, const⟩ := exists_constHom (k₀ := F.sqConsts) (k := k) (σ := σ) fun ⟨C, _, e⟩ => e ▸ h.const C
  have push {M x} (m : x ∈ sp (Op F.sqConsts.lin) M) : ofFEmb σ x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' M) := by simpa [sp] using map_mem_span_image₂ f (ofFEmb σ).toRingHom const m
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Set.image_eq_range .. ▸ m)
  choose z inside w eq using fun s : S => den.mem s s.2
  obtain ⟨A, B, cA, cB, dis, oA, oB⟩ : ∃ A B : Set Site, A.Countable ∧ B.Countable ∧ Disjoint A B ∧ Lies A (fun s : S => s.1) ∧ Lies B τ := by
    obtain ⟨g, left, right⟩ := exists_tens den.sep
    obtain ⟨A, a, cA, oA⟩ := (lies_pi.2 fun s : S => inv_smul_smul g s.1 ▸ (left s s.2 ▸ lies_ev s.1 : Lies _ (g • s.1)).image g⁻¹).exists_countable
    obtain ⟨B, b, cB, oB⟩ := (inv_smul_smul g τ ▸ (right τ (by simp) ▸ lies_range_odd_oddEmbedding τ : Lies _ (g • τ)).image g⁻¹ : Lies _ τ).exists_countable
    exact ⟨A, B, cA, cB, (Set.disjoint_image_of_injective g⁻¹.injective (Set.disjoint_range_iff.2 TestsBoundedBy.even_ne_odd)).mono a b, oA, oB⟩
  obtain ⟨R, -, cR, oR⟩ := (Nominal.lies fun s => emb (Op k.lin) (Op Ω) (c s).unop).exists_countable
  obtain ⟨g, fix, far⟩ := GaussianFoundations.exists_copy cA cB (cA.union cR) dis
  have off := (ofFEmb σ).lies_iff.2 ((oB.image g).mono far.subset_compl_left)
  have on (s : S) := (oR.apply s).mono (Set.subset_union_right (s := A))
  refine ⟨g⁻¹, ∑ s, c s • ofFEmb σ (g • z s), ofFEmb σ (g • τ), ?_, (den.unit.map (MulSemiringAction.toRingHom _ _ g)).map _,
    ⟨_, (lying _ (A ∪ R)).sum_mem fun s _ => (lying _ _).mul_mem ((ofFEmb σ).lies_iff.2 ((oA.apply s).mono Set.subset_union_left)) (on s), off⟩, ?_⟩
  · simp only [List.forall_mem_cons, ← map_smul, inv_smul_smul, push mem, Finset.smul_sum]
    refine ⟨sum_mem fun s _ => ?_, by simp⟩
    convert Submodule.smul_mem _ (MulOpposite.op (g⁻¹ • (c s).unop)) (push (inside s)) using 1
    change g⁻¹ • (_ * emb (Op k.lin) (Op Ω) _) = _ * emb (Op k.lin) (Op Ω) _
    rw [smul_mul', map_smul, inv_smul_smul, MulOpposite.unop_op, map_smul]
  refine le_trans (le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_left (ofFEmb σ (g • y)) (∑ s, c s • ofFEmb σ (g • w s)))) (by simpa using small)
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ * emb (Op k.lin) (Op Ω) _ * _ - _ * emb (Op k.lin) (Op Ω) _ = _ * (_ * emb (Op k.lin) (Op Ω) _)
  rw [(Apart.commute ⟨_, on s, off⟩).right_comm, ← sub_mul, ← mul_assoc, ← map_mul, ← map_mul, ← map_sub, ← smul_mul', ← eq, smul_sub, smul_mul', (oA.apply s).fixed fix]

end FormsAsCovers.Summit.Closed
