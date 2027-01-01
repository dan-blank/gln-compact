import GaussianModel.MaassForms.HardSubspace.Permutations.SecondDifferences

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Laurent Finset Equiv
open scoped BigOperators
variable {K : Lin} {α β : Type*} {C : Class K} {f f' : (Op K)ˣ} {S S' : Set Site} {X Y : K.Sub Unit} {δ : ℝ}

def automorphismSubgroup (C : Class K) : Subgroup (Op K)ˣ where
  __ := (ops C).toSubmonoid.comap (Units.coeHom _)
  inv_mem' {f} h := by
    have : f⁻¹.1.graph = f.1.graph.comap (.pair .snd .fst) := Lin.Sub.rel_ext fun v w => by
      refine Iff.trans (b := f.1.graph.Rel w v) ?_ (by simp [Lin.Sub.Rel])
      simp only [Op.rel_graph]; constructor <;> intro e <;> rw [← e, ← Op.mul_apply] <;> simp
    exact show C f⁻¹.1.graph from this ▸ C.comap h

variable [Tensor K] [Fintype α] {Q : Partition K α} {g : α → (Op K)ˣ}

theorem commute_of_mem_auts_of_disjoint (h : f ∈ automorphismSubgroup (On S)) (k : f' ∈ automorphismSubgroup (On S')) (d : Disjoint S S') : Commute f f' :=
  Units.ext (Op.tensor (Op.apart_iff.2 (On.indep h k d))).1

def mixtures (Q : Partition K α) : Subgroup ((α → (Op K)ˣ) × (Op K)ˣ) where
  carrier := {p | ∀ a, (p.1 a).1 ∈ keeps (Q a) ∧ ∀ v ∈ el (Q a), p.2.1 v = (p.1 a).1 v}
  one_mem' _ := ⟨one_mem _, fun _ _ => rfl⟩
  mul_mem' h k a := ⟨mul_mem (h a).1 (k a).1, fun v m => by simp [(k a).2 v m, (h a).2 _ ((k a).1 v m)]⟩
  inv_mem' {p} h a := by
    have : (p.1 a)⁻¹.1 ∈ keeps (Q a) := act_eq_iff.1 (by nth_rw 1 [← act_eq_iff.2 (h a).1, ← act_mul]; simp)
    refine ⟨this, fun v m => (Op.isUnit_iff_bijective.1 p.2.isUnit).1 (Eq.trans ?_ ((h a).2 _ (this v m)).symm)⟩
    rw [← Op.mul_apply, ← Op.mul_apply]; simp

theorem exists_mixture (h : ∀ a, g a ∈ automorphismSubgroup Q.Off) : ∃ f, (g, f) ∈ mixtures Q := by
  classical
  have e (g : α → (Op K)ˣ) a v (m : v ∈ el (Q a)) : (∑ a, (g a).1 * proj Q {a}) v = (g a).1 v := by simp [proj_apply Q m, apply_ite]
  have i (g : α → (Op K)ˣ) (h : ∀ a, g a ∈ automorphismSubgroup Q.Off) : (∑ a, (g⁻¹ a).1 * proj Q {a}) * ∑ a, (g a).1 * proj Q {a} = 1 :=
    op_ext Q fun a v m => by rw [Op.mul_apply, e g a v m, e _ a _ (keeps_of_indep (f := (g a).1) (h a a).symm v m), ← Op.mul_apply]; simp
  exact ⟨⟨_, _, i g⁻¹ fun a => inv_mem (h a), i g h⟩, fun a => ⟨keeps_of_indep (h a a).symm, e g a⟩⟩

section
variable (h : (g, f) ∈ mixtures Q)
include h

theorem mixture_eq : f.1 = ∑ a, (g a).1 * proj Q {a} := by
  classical exact op_ext Q fun a v m => by simpa [proj_apply Q m, apply_ite] using (h a).2 v m

theorem mixture_mem (q : Q.In C) (k : ∀ a, g a ∈ automorphismSubgroup C) : f ∈ automorphismSubgroup C :=
  show f.1 ∈ ops C from mixture_eq h ▸ sum_mem fun a _ => mul_mem (k a) (proj_mem Q q)

theorem mixture_into [Fintype β] {c : α → β} (p : ∀ b, proj Q (c ⁻¹' {b}) ∈ into X Y) (e : ∀ a b, c a = c b → g a = g b)
    (k : ∀ a, (g a).1 ∈ keeps Y) : act f X ≤ Y := by
  classical
  rw [act_apply, ← mem_into, ← mul_one f.1, ← sum_proj Q c, mul_sum]; refine sum_mem fun b _ => ?_
  obtain ⟨u, m, r⟩ : ∃ u ∈ keeps Y, ∀ a, c a = b → (g a).1 = u := by
    by_cases x : ∃ a, c a = b
    · obtain ⟨a, rfl⟩ := x; exact ⟨_, k a, fun _ r => by rw [e _ _ r]⟩
    · exact ⟨1, one_mem _, by simp_all⟩
  convert mul_mem_into m (p b) using 1
  exact op_ext Q fun a v n => by by_cases x : c a = b <;> simp [proj_apply Q n, x, (h a).2 v n, r]

theorem norm_mixture_le (o : ∀ a, g a ∈ automorphismSubgroup Q.Off) (l : ∀ a, ‖(g a).1 - 1‖ ≤ δ) : ‖f.1 - 1‖ ≤ δ := by
  refine (rk_mono (b := Q.mix fun a => ((g a).1 - 1).range) (le_iff_elements_le.2 fun w m => ?_)).trans ?_
  · obtain ⟨v, rfl⟩ : ∃ v, (f.1 - 1) v = w := Op.mem_range.1 m
    rw [← Op.one_apply (a := v)]; nth_rw 3 [← sum_proj_single Q]; rw [Op.sum_apply, map_sum, Q.mix_unit]
    refine sum_mem fun a _ => le_iff_elements_le.1 (le_sup (f := fun a => ((g a).1 - 1).range ⊓ Q a) (mem_univ a)) ?_
    rw [Op.sub_apply, (h a).2 _ (proj_single_mem Q)]
    exact ⟨Op.mem_range.2 ⟨_, rfl⟩, sub_mem (H := el (Q a)) ((h a).1 _ (proj_single_mem Q)) (proj_single_mem Q)⟩
  · exact (Q.rk_mix fun a => Class.map _ (sub_mem (H := ops Q.Off) (o a) (one_mem _))).trans_le (Q.mean_le fun a _ => l a)

end

theorem mixture_prod {R} {g : Fin R → α → (Op K)ˣ} {f : Fin R → (Op K)ˣ} (h : ∀ i, (g i, f i) ∈ mixtures Q) :
    (fun a => (List.ofFn (g · a)).prod, (List.ofFn f).prod) ∈ mixtures Q := by
  induction R with
  | zero => exact one_mem _
  | succ R ih => simp only [List.ofFn_succ]; exact mul_mem (h 0) (ih fun i => h i.succ)

theorem prod_ofFn_mul {G : Type*} [Monoid G] {R} {f g : Fin R → G} (h : Pairwise fun i j => Commute (g i) (f j)) :
    (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction R with
  | zero => simp
  | succ R ih =>
    simp only [List.ofFn_succ, List.prod_cons, ih (h.comp_of_injective (Fin.succ_injective _))]
    exact (Commute.list_prod_right _ _ (List.forall_mem_ofFn_iff.2 fun j => h (Fin.succ_ne_zero j).symm)).mul_mul_mul_comm ..

theorem exists_product {R} {S : Fin R → Set Site} {P : Fin R → Partition K α} (d : Pairwise fun i j => Disjoint (S i) (S j))
    (o : ∀ i, (P i).In (On (S i))) : ∃ E : Partition K (Fin R → α), E.In (On (⋃ i, S i)) ∧ ∀ k, rk (E k) = ∏ i, rk (P i (k i)) ∧ ∀ i, E k ≤ P i (k i) := by
  induction R with
  | zero => exact ⟨⟨fun _ => ⊤, by simp, by simp⟩, fun _ => Class.top _, by simp⟩
  | succ R ih =>
    obtain ⟨E, e, h⟩ := ih (d.comp_of_injective (Fin.succ_injective _)) fun i => o i.succ
    let F := (P 0).prod E fun k => (o 0).off_of_disjoint (Set.disjoint_iUnion_left.2 fun i => d (Fin.succ_ne_zero i)) (e k)
    have r k : F.map (Fin.consEquiv fun _ => α) k = F (k 0, Fin.tail k) := by
      rw [map_eq_span, ← Equiv.image_symm_eq_preimage, Set.image_singleton, ← coe_singleton, span_coe, sup_singleton]; rfl
    refine ⟨F.map (Fin.consEquiv fun _ => α), .map (.prod ((o 0).subset (Set.subset_iUnion ..)) (e.subset (Set.iUnion_subset fun _ => Set.subset_iUnion ..))) _,
      fun k => ?_⟩
    rw [r]; unfold F; erw [Partition.rk_prod, (h _).1, Fin.prod_univ_succ]
    exact ⟨rfl, Fin.cases inf_le_left fun i => inf_le_right.trans ((h _).2 i)⟩

variable {R T : ℕ} {μ : Type} [Fintype μ] {π : α → Perm (Fin R)} {B : (Fin R → μ) → K.Sub Unit}

end Maass.HardSubspace₂.Permutations
