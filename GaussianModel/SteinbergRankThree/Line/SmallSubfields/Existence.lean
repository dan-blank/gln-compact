import GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs
import GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Lin.Sub
open RankTwoForms (IsPart finitary)

variable {L : Lin} {Z : GaussianFoundations.Flow} {ι κ : Type} [Finite ι] [Finite κ]

section
variable [Sited L] {F : SubField L}

theorem isPart_iff : IsPart F ↔ ∃ s : Set (Σ n, L.Sub (Fin n)), s.Countable ∧ (∀ X ∈ s, ∃ S : Finset Site, On S X.2) ∧ F = ⨆ X ∈ s, .single X.2 := by
  constructor
  · rintro ⟨I, _, s, _, A, f, rfl⟩
    refine ⟨.range fun i => ⟨_, (A i).reindex (Finite.equivFin _)⟩, Set.countable_range _, Set.forall_mem_range.2 fun i => ?_, ?_⟩
    · obtain ⟨S, s, o⟩ := f i
      exact ⟨s.toFinset, Class.reindex _ (by simpa)⟩
    · rw [iSup_range]
      exact eq_of_forall_ge_iff fun E => by simp only [SubField.gen_le, iSup_le_iff, SubField.single_le, Class.reindex_iff]
  · rintro ⟨s, c, f, rfl⟩
    have := c.to_subtype
    rw [iSup_subtype']
    exact .iSup fun X => .single ((f _ X.2).elim fun S o => ⟨S, S.finite_toSet, o⟩)

end

variable [World L] {Θ : Integers.Theta L} {N : Cover Θ Z} {F : SubField L} {X : L.Sub ι}

theorem _root_.GaussianFoundations.Integers.Acts.turn_mem (ρ : Acts Z F) {T} (t : Neutral T) (x : F X) : F (turn T X) := F.turn (ρ.constants_le t) x

theorem _root_.GaussianFoundations.Integers.Acts.apply_turn (ρ : Acts Z F) (z) {T} (t : Neutral T) (x : F X) : ρ z (turn T X) = turn T (ρ z X) :=
  ((ρ z).map_turn (ρ.constants_le t) x).trans (by rw [ρ.const z t])

namespace SmallField
variable (𝔽 : SmallField N)

theorem le_def {𝔽 𝔼 : SmallField N} : 𝔽 ≤ 𝔼 ↔ 𝔽.field ≤ 𝔼.field := .rfl

theorem isPart : IsPart 𝔽.field := isPart_iff.2 𝔽.small

instance : IsRich 𝔽.field.lin := 𝔽.rich.isRich_lin

def move (z : Z) : SitedFieldEmbedding 𝔽.field.lin 𝔽.field.lin :=
  ((N.act z).restrict 𝔽.le).toSitedFieldEmbedding.codRestrict _ fun _ _ X => 𝔽.act_mem z (𝔽.field.incl_mem X)

theorem incl_move (z) (X : 𝔽.field.lin.Sub ι) : 𝔽.field.incl (𝔽.move z X) = N.act z (𝔽.field.incl X) := SitedFieldEmbedding.incl_codRestrict ..

def action : Action Z 𝔽.field.lin where
  toFun := 𝔽.move
  one_apply X := 𝔽.field.incl.eq_iff.1 (by rw [incl_move, N.act.one_apply (𝔽.le (𝔽.field.incl_mem X))])
  mul_apply z z' X := 𝔽.field.incl.eq_iff.1 (by simp only [incl_move, N.act.mul_apply _ _ (𝔽.le (𝔽.field.incl_mem X))])
  continuous X := 𝔽.field.toLin.continuous (fun z => 𝔽.act_mem z (𝔽.field.incl_mem X)) (N.act.continuous (𝔽.le (𝔽.field.incl_mem X)))

@[simp] theorem incl_action (z) (X : 𝔽.field.lin.Sub ι) : 𝔽.field.incl (𝔽.action z X) = N.act z (𝔽.field.incl X) := 𝔽.incl_move z X

variable [HasCopies L]

theorem exists_ge (p : IsPart F) (l : F ≤ N.field) : ∃ 𝔽 : SmallField N, F ≤ 𝔽.field := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := p
  have a := SubField.gen_le.1 l
  let E : SubField L := ⨆ i, .gen fun z => N.act z (A i)
  have m i z : E (N.act z (A i)) := SubField.mem_iSup i (SubField.gen_self (fun z => N.act z (A i)) z)
  have p : IsPart E := .iSup fun i => .of_separable (TopologicalSpace.isSeparable_range (N.act.continuous (a i))) fun z =>
    (f i).imp fun _ => .imp_right (N.act.on z (a i))
  obtain ⟨C, c, q, r, o⟩ := (RankTwoForms.merges_constants L).exists_isPart_rich_le p (le_baseConstants_of_swaps (.of_hasSwaps HasCopies.swaps))
  have k : C ≤ (C ⊔ E) ⊓ constants L := le_inf le_sup_left c
  have act z : C ⊔ E ≤ into (N.act z) (C ⊔ E) :=
    sup_le (fun _ _ X x => into_apply.2 ⟨N.act.constants_le (c x), (N.act.const z (c x)).symm ▸ SubField.sup_left x⟩)
      (iSup_le fun i => SubField.gen_le.2 fun u => into_apply.2 ⟨N.act.mem u (a i), N.act.mul_apply u z (a i) ▸ SubField.sup_right (m i _)⟩)
  exact ⟨⟨C ⊔ E, fun _ _ _ x => (act 1 x).1, fun z _ x => (act z x).2, r.packings.mono k, (swaps_baseConstants r.swaps).mono k (sup_le le_baseConstantPart o),
    isPart_iff.1 (q.sup p)⟩, SubField.gen_le.2 fun i => SubField.sup_right (N.act.one_apply (a i) ▸ m i 1)⟩

theorem exists_bound {I : Type*} [Countable I] (𝔽 : I → SmallField N) : ∃ 𝔼, ∀ i, 𝔽 i ≤ 𝔼 := by
  have : Countable (Shrink.{0} I) := (equivShrink.{0} I).symm.injective.countable
  obtain ⟨𝔼, l⟩ := exists_ge (.iSup fun i : Shrink.{0} I => (𝔽 ((equivShrink.{0} I).symm i)).isPart) (iSup_le fun _ => le _)
  exact ⟨𝔼, (equivShrink.{0} I).symm.surjective.forall.2 (iSup_le_iff.1 l)⟩

instance instNonempty : Nonempty (SmallField N) := (exists_bound Empty.elim).nonempty

instance instIsDirectedOrder : IsDirectedOrder (SmallField N) := ⟨fun a b => (exists_bound ![a, b]).imp fun _ h => ⟨h 0, h 1⟩⟩

instance : CountableInterFilter (atTop : Filter (SmallField N)) := ⟨fun S c m => by
  have := c.to_subtype
  choose 𝔽 h using fun s : S => mem_atTop_sets.1 (m s s.2)
  exact mem_atTop_sets.2 ((exists_bound 𝔽).imp fun _ l _ k s m => h ⟨s, m⟩ _ ((l _).trans k))⟩

theorem eventually_ge (p : IsPart F) (l : F ≤ N.field) : ∀ᶠ 𝔽 : SmallField N in atTop, F ≤ 𝔽.field :=
  eventually_atTop.2 ((exists_ge p l).imp fun _ h _ => h.trans)

theorem eventually_mem {S : Set Site} (x : N.field X) (s : S.Finite) (o : On S X) : ∀ᶠ 𝔽 : SmallField N in atTop, 𝔽.field X := by
  simpa only [SubField.single_le] using eventually_ge (.single ⟨S, s, o⟩) (SubField.single_le.2 x)

theorem eventually_forall_mem {α : Type} {A : α → L.Sub ι} (s : TopologicalSpace.IsSeparable (.range A)) (x : ∀ a, N.field (A a))
    (f : ∀ a, finitary (A a)) : ∀ᶠ 𝔽 : SmallField N in atTop, ∀ a, 𝔽.field (A a) := by
  simpa only [SubField.gen_le] using eventually_ge (.of_separable s f) (SubField.gen_le.2 x)

end SmallField
end SteinbergRankThree
