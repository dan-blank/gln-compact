import GaussianModel.MaassForms.Variety.Roof.Basic
import GaussianModel.MaassForms.Variety.Cut.Basic
import GaussianModel.MaassForms.RichFields.ExactIsomorphism
import GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass.Varieties.Printed.Roofs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Filter Maass.Roofs
noncomputable section

section Term
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {U X Y R M : Sys Ω} {A B C D N P Q : Ω.Sub Unit} {S : Set Site} {ε : ℝ}
  {α : Type} [Fintype α] {Z : α → Ω.Sub Unit}

theorem inf_iSup_indep (i : ∀ a, Indep N (Z a)) : N ⊓ ⨆ a, Z a = ⨆ a, N ⊓ Z a := by
  simp only [← sup_univ_eq_iSup]
  induction (univ : Finset α) using cons_induction with
  | empty => simp
  | cons a s _ h => rw [sup_cons, sup_cons, (i a).inf_sup (Cut.indep_sup fun a _ => i a), h]

def Lies (k F : SubField Ω) (M : Sys Ω) : Prop := k M.source ∧ F M.kernel

omit [Complete Ω] in
@[simp] theorem lies_sys : Lies k F (sys N A) ↔ k N ∧ F A := by simp [Lies]

omit [Complete Ω] in
theorem Lies.mul (x : Lies k F X) (y : Lies k F Y) : Lies k F (X * Y) := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  rw [lies_sys] at x y
  rw [sys_mul n a n' a', lies_sys]
  exact ⟨k.inf x.1 y.1, Class.sup _ x.2 y.2⟩

def IsSumOn (k F : SubField Ω) (U : Sys Ω) (C A : Ω.Sub Unit) : Prop := ∃ (α : Type) (_ : Fintype α) (Z : α → Ω.Sub Unit),
  ⨆ a, Z a = C ∧ ∑ a, exc (Z a) A = exc C A ∧ ∀ a, ∃ M, Lies k F M ∧ sys (Z a) A = U * M

def IsSum (k F : SubField Ω) (U X : Sys Ω) : Prop := ∃ C A, IsSumOn k F U C A ∧ sys C A = X

theorem isSum_sys : IsSum k F U (sys C A) ↔ IsSumOn k F U C A := by
  refine ⟨fun ⟨C', A', ⟨α, _, Z, z, e, m⟩, h⟩ => ?_, fun h => ⟨_, _, h, rfl⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 h
  exact ⟨α, ‹_›, fun a => perm g (Z a), by rw [← z, Emb.map_iSup], by simpa, by simpa⟩

theorem IsSum.bot : IsSum k F U (sys ⊥ A) := isSum_sys.2 ⟨Empty, inferInstance, ⊥, by simp [exc]⟩

theorem IsSum.one (m : Lies k F X) : IsSum k F 1 X :=
  ⟨_, _, ⟨Unit, inferInstance, fun _ => X.source, by simp, by simp, fun _ => ⟨X, m, by simp⟩⟩, X.sys_source⟩

theorem IsSum.sup (h : IsSum k F U (sys C A)) (h' : IsSum k F U (sys D A)) (e : exc D (A ⊔ C) = exc D A) : IsSum k F U (sys (C ⊔ D) A) := by
  obtain ⟨α, _, Z, z, s, m⟩ := isSum_sys.1 h
  obtain ⟨β, _, Z', z', s', m'⟩ := isSum_sys.1 h'
  exact isSum_sys.2 ⟨α ⊕ β, inferInstance, Sum.elim Z Z', by simp [iSup_sum, z, z'], by simp [s, s', sup_comm C, Hulls.excess_sup_eq_add₅, e], Sum.rec m m'⟩

theorem IsSum.of_mul (h : IsSum k F (M * U) X) (m : Lies k F M) : IsSum k F U X := by
  obtain ⟨C, A, ⟨α, _, Z, z, s, h⟩, e⟩ := h
  exact ⟨C, A, ⟨α, _, Z, z, s, fun a => (h a).elim fun Y y => ⟨_, m.mul y.1, by rw [y.2, mul_comm M, mul_assoc]⟩⟩, e⟩

theorem IsSum.mul_left (h : IsSum k F U X) (M) : IsSum k F (M * U) (M * X) := by
  obtain ⟨_, A, ⟨α, _, Z, rfl, s, h⟩, rfl⟩ := h
  obtain ⟨N, B, S, -, o, n, b, rfl⟩ := M.exists_apart (Option.elim · A Z)
  have z (a) : On S (Z a) := o (some a)
  have a : On S A := o none
  rw [mul_comm _ (sys _ A), sys_mul (on_iSup z) a n b]
  refine isSum_sys.2 ⟨α, ‹_›, fun i => Z i ⊓ N, ?_, ?_, fun i => (h i).imp fun Y y => ⟨y.1, ?_⟩⟩
  · simpa only [inf_comm N] using (inf_iSup_indep fun i => (On.indep_compl (z i) n).symm).symm
  · simp only [excess_inf_sup_of_on_compl₂ (z _) a n b, excess_inf_sup_of_on_compl₂ (on_iSup z) a n b, ← sum_mul, s]
  · rw [← sys_mul (z i) a n b, y.2, mul_comm, mul_assoc]

theorem exists_compl_off (r : k.Rich) (a : old k A) (n : k N) (c : S.Countable) (o : On Sᶜ A) (o' : On Sᶜ N) :
    ∃ C, k C ∧ On Sᶜ C ∧ A ⊓ C = ⊥ ∧ A ⊓ N ⊔ C = N ∧ rk C = exc N A := by
  obtain ⟨C, m, -, z, s, e⟩ := r.exists_compl_in a n
  obtain ⟨g, f, o⟩ := exists_perm_off_family (ι := fun _ => Unit) c (X := ![A, N]) (Fin.forall_fin_two.2 ⟨o, o'⟩) fun _ : Unit => C
  simp at f
  exact ⟨perm g C, k.perm_mem g m, o (), by simpa [f] using congrArg (perm g ·) z, by simpa [f] using congrArg (perm g ·) s, by simpa⟩

theorem exists_relations (r : k.Rich) (c : k C) (z : k D) (d : Disjoint C N) (l : rk D ≤ rk N) (h : exc N (C ⊔ D) ≤ ε) :
    ∃ Z, k Z ∧ IsCompl C Z ∧ exc D Z ≤ ε := by
  have o := r.swaps_iff_le_exchangeable.1 r.swaps c
  obtain ⟨E, m, le, e, -, rank⟩ := r.exists_compl_in o z
  obtain ⟨Z, z, ge, i⟩ := r.exists_common_compl_ge (Y := fun _ : Unit => C) (fun _ => o) (by simp) m fun _ => e
  refine ⟨Z, z, i (), (excess_mono₃ le_rfl ge).trans ?_⟩
  have a := excess_triangle₄ N (C ⊔ D) C
  rw [excess_eq_rank_sub_rank_inf₂ N C, d.symm.eq_bot, rk_bot] at a
  have b := excess_sup_le₂ C D C
  rw [excess_self₃] at b
  rw [excess_of_ge₂ le]
  linarith

def Fills (k : SubField Ω) (X R : Sys Ω) : Prop := ∃ N A Z : Ω.Sub Unit, k Z ∧ IsCompl N Z ∧ sys N A = X ∧ sys ⊤ (N ⊓ A ⊔ Z) = R

end Term

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {U X R : ∀ n, Sys (Ω n)}

theorem of_fills (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, Fills (𝓕.const n) (X n) (R n)) : 𝓕.Rational R ∧ 𝓕.Incl X R ∧ 𝓕.cls R ≤ 𝓕.cls X := by
  have : ∀ᶠ n in 𝓕.𝒰, (R n).Over (𝓕.const n) (𝓕.field n) ∧ Sys.Incl (𝓕.const n) 0 (X n) (R n) ∧ Sys.Covers (𝓕.const n) 0 (X n) (R n) ∧
      ∀ i Λ, 0 ≤ Λ → ((𝓕.term n).height i).tilt (R n) Λ ≤ ((𝓕.term n).height i).tilt (X n) Λ := by
    filter_upwards [h, x.over] with n ⟨N, A, Z, z, c, e, f⟩ x
    rw [← e, Sys.over_sys] at x
    rw [← e, ← f]
    have le := (𝓕.term n).le
    have a := (𝓕.field n).inf (le x.1) x.2.1
    have b := Class.sup _ a (le z)
    have s : Cut.Spans (𝓕.const n) (sys N A) (sys ⊤ (N ⊓ A ⊔ Z)) := ⟨N, A, Z, _, x.1, z, le_sup_right, (Cut.inf_fill c).symm, rfl, by rw [c.sup_eq_top]⟩
    refine ⟨Sys.over_sys.2 ⟨Class.top _, b, by rw [Cut.excess_top_inf_sup_of_isCompl c]; exact x.2.2⟩,
      Sys.incl_sys le_top (by simp [Cut.inf_fill c]) (by simp [Cut.excess_top_inf_sup_of_isCompl c, excess_eq_rank_sub_rank_inf₂ N, Cut.inf_fill c]),
      fun M m Λ l => by simp [(s.mul_right m.source).hull_eq l], fun i Λ l => ?_⟩
    rw [Height.tilt_sys _ (Class.top _) b, Height.tilt_sys _ (le x.1) x.2.1, Cut.excess_top_inf_sup_of_isCompl c]
    refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (tiltHt_sup_neutral l (((𝓕.term n).height i).neutral z) _)) x.2.2.le
    simp [a, le z, le x.1, x.2.1]
  simp only [eventually_and] at this
  obtain ⟨o, i, c, t⟩ := this
  have r := (Over.rational (𝓕 := 𝓕) o fun i Λ => le_trans (le_of_tendsto_of_tendsto (Over.tendsto_tilt o i Λ.cast_nonneg) (x.over.tendsto_tilt i Λ.cast_nonneg)
    (t.mono fun n t => div_le_div_of_nonneg_right (t i _ (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)) (𝓕.unit_pos n).le)) (x.tilt_le i Λ)).1
  exact ⟨r, incl_of_zero i, (covers_of_zero c).cls_le x r⟩

end
end Maass.Varieties.Printed.Roofs
