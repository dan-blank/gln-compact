import GaussianModel.RankTwo.BaseChange.Values.GenericPoints
import GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Values

variable {E Ω Ω' : Lin} [Tensor E] [Tensor Ω] [Tensor Ω'] {ι α β : Type} [Finite ι] {m : ℕ}

def Fun.value (Ω : Lin) [Tensor Ω] (a : Fin m) : SitedFieldEmbedding (Fun Ω) (FieldUltrapower (tuples m) Ω) := FieldUltraproduct.reindex (fun _ => Ω) (tendsto_tuples a)

@[simp] theorem Fun.value_ultralimit (a : Fin m) (y : ℕ → Ω.Sub ι) : value Ω a (ulim _ y) = ulim _ fun t : Fin m → ℕ => y (t a) := FieldUltraproduct.reindex_ultralimit ..

@[simp] theorem Fun.value_const (a : Fin m) (X : Ω.Sub ι) : value Ω a (const Ω X) = udiag _ Ω X := by rw [← ulim_const_eq_ultrapowerDiagonal, value_ultralimit, ulim_const_eq_ultrapowerDiagonal]

namespace Surf
variable [Complete E] [Complete Ω] [Complete Ω'] {S : Surf E} {j : SitedFieldEmbedding E Ω} {j' : SitedFieldEmbedding E Ω'} {F : SubField Ω} {F' : SubField Ω'}

variable (S j) in
theorem generic_moving : S.Generic ((Fun.const Ω).comp j) (Fun.const Ω).range ((Fun.map j).toPartialFieldEmb _) :=
  ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ X => SitedFieldEmbedding.range_self _ (j X), by
    rintro ι _ _ Y ⟨C, -, rfl⟩ -
    rw [← Fun.map_map rfl, ← Fun.map_const (Fun.const Ω), ← Hom.map_inf, Emb.rk_eq]; rfl⟩

theorem Generic.map {z} (h : S.Generic j F z) (σ : SitedFieldEmbedding Ω Ω') : S.Generic (σ.comp j) (F.image σ) (σ.compPartialFieldEmb z) :=
  ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, h.mem X, rfl⟩, by
    rintro ι _ _ Y ⟨C, c, rfl⟩ y
    change rk (σ C ⊓ σ (z Y)) = _
    rw [← Fun.map_map rfl, ← Fun.map_const σ, ← Hom.map_inf, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, h.rk_eq c y]⟩

theorem Generic.extend {z z'} (h : S.Generic j F z) (h' : S.Generic j' F' z') (σ : PartialFieldEmb F Ω') (l : σ.range ≤ F') (b : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (j X) = j' X) :
    ∃ τ : PartialFieldEmb (F ⊔ z.range) Ω', τ.range ≤ F' ⊔ z'.range ∧ (∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, F C → τ C = σ C) ∧
      ∀ {ι : Type} [Finite ι] {Y : (Fun E).Sub ι}, S.V.field Y → τ (z Y) = z' Y := by
  obtain ⟨τ, c, f⟩ := σ.exists_sup (z'.comp z.symm fun _ _ _ => z.symm_mem) (by
    rintro ι _ _ C ⟨Y, f, rfl⟩ c
    change rk (z' (z.symm (z Y)) ⊓ σ C) = rk (z Y ⊓ C)
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
    rw [z.symm_apply_apply f, inf_comm, inf_comm _ C]
    refine tendsto_nhds_unique (h'.tendsto (l (σ.range_self c)) f) ((h.tendsto c f).congr fun n => ?_)
    rw [← b, ← σ.rk_eq (F.inf c (h.mem _)), σ.map_inf c (h.mem _)])
  replace f {ι : Type} [Finite ι] {Y : (Fun E).Sub ι} (y : S.V.field Y) : τ (z Y) = z' Y := (f (z.range_self y)).trans (congrArg (z' ·) (z.symm_apply_apply y))
  exact ⟨τ, range_sup_le τ (fun _ _ _ x => c x ▸ SubField.sup_left (l (σ.range_self x))) (by rintro _ _ _ ⟨Y, y, rfl⟩; exact f y ▸ SubField.sup_right (z'.range_self y)), c, f⟩

namespace Independent
variable [LinearOrder α] {z : α → PartialFieldEmb S.V.field Ω} {z' : α → PartialFieldEmb S.V.field Ω'}

theorem generic (h : S.Independent j F z) (l : j.range ≤ F) (s : Finset α) {a} (n : a ∉ s) : S.Generic j (F ⊔ ⨆ b ∈ s, (z b).range) (z a) := by
  have lt {s : Finset α} {a} (p : ∀ b ∈ s, b < a) : S.Generic j (F ⊔ ⨆ b ∈ s, (z b).range) (z a) := (h a).mono (l.trans le_sup_left) (sup_le_sup_left (biSup_mono p) _)
  have e (a) (s : Finset α) : F ⊔ ⨆ b ∈ insert a s, (z b).range = (F ⊔ ⨆ b ∈ s, (z b).range) ⊔ (z a).range := by rw [Finset.iSup_insert]; ac_rfl
  induction s using Finset.induction_on_max with
  | empty => exact lt (by simp)
  | insert b s p ih =>
    obtain q | q := lt_or_ge b a
    · exact lt (by grind)
    · exact e b s ▸ (ih (by grind)).symm (e a s ▸ lt (by grind))

theorem comp [Finite β] [Preorder β] (h : S.Independent j F z) (l : j.range ≤ F) {π : β → α} (i : π.Injective) : S.Independent j F fun b => z (π b) := fun a =>
  (h.generic l ((Set.toFinite (.Iio a)).toFinset.image π) (by simp [i.eq_iff])).mono (l.trans le_sup_left)
    (sup_biSup_le F (fun a => (z a).range) π (by simp [i.eq_iff]))

theorem extend [Finite α] (h : S.Independent j F z) (h' : S.Independent j' F' z') (le : j.range ≤ F) (σ : PartialFieldEmb F Ω') (l : σ.range ≤ F')
    (b : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (j X) = j' X) :
    ∃ τ : PartialFieldEmb (F ⊔ ⨆ a, (z a).range) Ω', τ.range ≤ F' ⊔ ⨆ a, (z' a).range ∧ (∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, F C → τ C = σ C) ∧
      ∀ a {ι : Type} [Finite ι] {Y : (Fun E).Sub ι}, S.V.field Y → τ (z a Y) = z' a Y := by
  have le' : j'.range ≤ F' := (SitedFieldEmbedding.range_le _).2 fun _ _ X => b X ▸ l (σ.range_self (le (j.range_self X)))
  suffices ∀ (s : Finset α) (G), F ⊔ ⨆ a ∈ s, (z a).range = G → ∃ τ : PartialFieldEmb G Ω', τ.range ≤ F' ⊔ ⨆ a ∈ s, (z' a).range ∧
      (∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, F C → τ C = σ C) ∧ ∀ a ∈ s, ∀ {ι : Type} [Finite ι] {Y : (Fun E).Sub ι}, S.V.field Y → τ (z a Y) = z' a Y by
    cases nonempty_fintype α
    simpa using this .univ (F ⊔ ⨆ a, (z a).range) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro G e; obtain rfl : F = G := (by simpa using e); exact ⟨σ, l.trans le_sup_left, by simp⟩
  | insert a s n ih =>
    intro G e
    obtain rfl : (F ⊔ ⨆ b ∈ s, (z b).range) ⊔ (z a).range = G := by rw [← e, Finset.iSup_insert]; ac_rfl
    obtain ⟨τ, r, c, f⟩ := ih _ rfl
    obtain ⟨υ, r', c', f'⟩ := (h.generic le s n).extend (h'.generic le' s n) τ r fun X => (c (le (j.range_self X))).trans (b X)
    exact ⟨υ, r'.trans_eq (by rw [Finset.iSup_insert]; ac_rfl), fun x => (c' (SubField.sup_left x)).trans (c x), (Finset.forall_mem_insert ..).2 ⟨f', fun b m _ _ _ y =>
      (c' (SubField.sup_right (le_iSup₂ (f := fun b (_ : b ∈ s) => (z b).range) b m ((z b).range_self y)))).trans (f b m y)⟩⟩

end Independent

end Surf
end RankTwoForms
