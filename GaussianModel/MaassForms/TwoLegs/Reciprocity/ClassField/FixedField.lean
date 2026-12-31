import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.PairedPlaces
import GaussianModel.Foundations.Motives.NumberFields.Cover.Tower

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open GaussianFoundations.Ideles (Place Onto)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Y Z : Flow} {q : Onto F Y} {div : Place F → L.Div}
  {ι : Type} [Finite ι] {X : L.Sub ι} {N : Cover Θ Z} {z w : Z} {c d : Y}

variable (Θ q div) in
structure Setup extends Numbers Θ div where
  deg : Module.finrank ℚ F ∣ 2
  θ : Classes Θ.primes Y
  ours : GivesPrimeIdealClasses q div θ
  moves : Moves θ

namespace Setup
variable (S : Setup Θ q div)

theorem spread : Spread S.θ := S.ours.spread

abbrev LF : SubField L := classField S.θ

abbrev act : Acts Y S.LF := S.spread.act

variable (N) in
abbrev group : Subgroup Z := fixingSubgroupOfFlow N S.field

theorem faithful (h : ∀ X : L.Sub Unit, S.LF X → S.act c X = X) : c = 1 :=
  by_contra fun n => (S.moves c n).elim fun A ⟨a, ne⟩ => ne (by simpa [S.spread.act_code a] using h _ (code_mem a 1))

variable [HasCopies L]

variable (N) in
abbrev rel : Subgroup (Z × Y) := S.spread.rel N

theorem le_fixed : S.field ≤ S.act.fixed := by
  obtain ⟨Z, M, _, e, one⟩ := S.exists_cover S.deg
  obtain ⟨le, r⟩ := S.spread.le_of_split (N := M) <| most_le_likely <| by
    filter_upwards [exists_frob M, S.frob_fixes S.deg e.ge] with x ⟨u, f⟩ h g
    rwa [← f.2, ← mul_one (Z.real _), ← one u ((h u f).2 (S.ours.given.1 g)), Z.real_mul_phase]
  exact e ▸ fun _ _ X m => S.act.fixed_apply.2 ⟨le m, fun g p => by simpa [p, M.act.one_apply m] using (Spread.rel_act (r g) (le m) m).symm⟩

theorem field_le_LF : S.field ≤ S.LF := S.le_fixed.trans S.act.fixed_le

theorem frob_conj (le : S.field ≤ N.field) (lie : Z.Lie) {Q : Z → Prop} (h : ∀ᶠ x in most Θ.primes, x ∈ S.θ.given → ∀ u, Frob N x u → Q u) :
    ∀ᶠ x in most Θ.primes, ∀ u, Frob N x u → ∀ g, g * u * g⁻¹ ∈ S.group N → ∃ k ∈ S.group N, Q (k * (g * u * g⁻¹) * k⁻¹) := by
  have index := S.index_dvd S.deg le
  filter_upwards [h, most_le_likely (S.frob_fixes S.deg le),
    eventually_imp_distrib_left.2 fun two => S.most_partner le two lie (h.and (most_le_likely (exists_frob N)))] with x h split partner u f g m
  obtain ⟨𝔭, s⟩ := (split u f).1 ((conj_mem_iff index).1 m)
  by_cases k : g ∈ S.group N
  · exact ⟨g⁻¹, inv_mem k, by simpa [mul_assoc] using h (S.ours.given.2 ⟨𝔭, s⟩) u f⟩
  obtain ⟨w, 𝔮, ne, t, ⟨good, u', f'⟩, swap⟩ := partner (((Nat.dvd_prime Nat.prime_two).1 S.deg).resolve_left fun e =>
    k ((Subgroup.index_eq_one.1 ((S.index_fixingSubgroupOfFlow S.deg le).trans e)).ge trivial)) 𝔭 s
  obtain ⟨γ, out, rfl⟩ := swap ne s t f f'
  exact ⟨γ * g⁻¹, (mul_mem_iff index).2 (iff_of_false out (mt inv_mem_iff.1 k)), by simpa [mul_assoc] using good (S.ours.given.2 ⟨𝔮, t⟩) _ f'⟩

theorem fixed_eq {U : SubField L} (ρ : Acts Y U) (lo : S.field ≤ U) (hi : U ≤ S.LF) (e : ∀ {ι : Type} [Finite ι] (c) (X : L.Sub ι), ρ c X = S.act c X) :
    ρ.fixed = S.field := by
  have ge : S.field ≤ ρ.fixed := fun _ _ X m => ρ.fixed_apply.2 ⟨lo m, by simpa only [e] using (S.act.fixed_apply.1 (S.le_fixed m)).2⟩
  let E : Above Θ .line := ⟨ρ.fixed, ρ.flow, S.le_field.trans ge, fun u t => by simp [ρ.flow_apply, e, S.spread.act_theta]⟩
  obtain ⟨a, b⟩ := Interpolation.out E S.θ.toLine fun _ _ B m => (S.spread.isCode_act (hi (ρ.fixed_le m))).of_pos (θ := S.θ) (θ' := S.θ.toLine) rfl rfl
    fun z z' p => (e ..).symm.trans ((ρ.apply_of_fixed z m).trans (p ▸ rfl))
  obtain ⟨Ω, cl⟩ := exists_isClosure Θ
  obtain ⟨Z, N, _, le⟩ := (FinitenessCriterion.out E.le (hasPackings Θ.constants_le) (rich E.act.constants_le).swaps a b).exists_cover cl
  have lie : Z.Lie := lie_iff.2 ⟨{1}, by simp, fun S s => S.eq_bot_iff_forall.2 s⟩
  let H := fixingSubgroupOfFlow N ρ.fixed
  have split (g : Z.ker) : ∀ᶠ x in most Θ.primes, x ∈ S.θ.given → ∀ u, Frob N x u → Z.phase u = g → g.1 ∈ H := by
    by_cases k : g.1 ∈ H; · simp [k]
    simp only [H, mem_fixers, not_forall, phase_eq g.2] at k
    obtain ⟨_, _, X, m, n, ne⟩ := k
    refine (S.spread.near_class (hi (ρ.fixed_le m)) n (dist_pos.2 (Ne.symm ne))).mono fun x h o u f p => ((h o u f).ne ?_).elim
    have flow t : ρ (Y.real t) X = N.act (Z.real t) X := N.flow_eq E le m (Flow.line.real t)
    rw [← e, ρ.apply_of_fixed _ m, flow, ← N.act.dist_mul n n _ _ u, inv_mul_cancel, N.act.one_apply n, ← p, Y.pos_inv, S.θ.pos_cls, ← f.2]; rfl
  let H₁ := (S.group N).subgroupOf Z.ker
  have all : (H.subgroupOf Z.ker).subgroupOf H₁ = ⊤ := eq_top_of_isConj fun g => by
    have o := (Z.continuous_phase.subtype_mk (p := (· ∈ Z.ker)) Z.pos_phase).tendsto' g.1.1 g.1 (Subtype.ext (phase_eq g.1.2)) ((isOpen_discrete {g.1}).mem_nhds rfl)
    obtain ⟨t, u, h, p⟩ := (dense_frob N (Q := fun y => y ∈ S.group N → ∃ k ∈ S.group N, k * y * k⁻¹ ∈ H) (S.frob_conj (ge.trans le) lie (Q := (· ∈ H)) <|
      (eventually_all.2 split).mono fun x h o u f => phase_mem_fixingSubgroupOfFlow.1 (h ⟨_, Z.pos_phase u⟩ o u f rfl)) o).exists
    replace p : Z.phase u = g.1.1 := by simpa using congrArg Subtype.val p
    obtain ⟨k, m, n⟩ := h (phase_mem_fixingSubgroupOfFlow.1 (p ▸ g.2))
    refine ⟨_, ?_, (isConj_iff.2 ⟨⟨⟨_, Z.pos_phase k⟩, phase_mem_fixingSubgroupOfFlow.2 m⟩, rfl⟩).symm⟩
    simpa only [map_mul, map_inv, p] using! phase_mem_fixingSubgroupOfFlow.2 n
  refine le_antisymm (fun κ (_ : Finite κ) X m => ?_) ge
  exact mem_of_fixingSubgroupOfFlow S.le_field (ge.trans le) (le m) fun g k p => phase_eq p ▸ all.ge (x := ⟨⟨g, p⟩, k⟩) trivial _ X m (le m)

theorem fixed_all : S.act.fixed = S.field := by
  let U (C : AnyCode S.θ) := S.field ⊔ fieldOf C.A
  have hi C : U C ≤ S.LF := sup_le S.field_le_LF (fieldOf_le_classField C.code)
  obtain ⟨_, M, -, eq, -⟩ := S.exists_cover S.deg
  have stable C c : U C ≤ into (S.act c) (U C) := by
    refine sup_le (fun _ _ X m => ?_) fun _ _ X m => ?_
    · obtain ⟨z, r⟩ := S.spread.surjective M c
      exact into_apply.2 ⟨S.field_le_LF m, le_sup_left (a := S.field) (eq.le (Spread.rel_act r (S.field_le_LF m) (eq.ge m) ▸ M.act.mem z (eq.ge m)))⟩
    · exact into_apply.2 ⟨fieldOf_le_classField C.code m, le_sup_right (a := S.field) (S.spread.act_mem C.code c m)⟩
  let ρ C : Acts Y (U C) := S.act.restrict (le_sup_of_le_right (constants_le_fieldOf _)) (hi C) fun _ _ c X m => (stable C c m).2
  have fixed C := S.fixed_eq (ρ C) le_sup_left (hi C) fun _ _ => rfl
  have galois C : IsGaloisExt S.field (U C) := fixed C ▸ (ρ C).isGaloisExt
  choose G _ _ _ _ _ E using galois
  refine le_antisymm (fun κ (_ : Finite κ) X k => ?_) S.le_fixed
  obtain ⟨m, inv⟩ := S.act.fixed_apply.1 k
  choose C B b d using fun ε : Set.Ioi (0 : ℝ) => (SubField.iSup_directed directed_codes).1 m _ (half_pos ε.2)
  obtain ⟨H, E', -, res⟩ := (Theory.out L).compositum (fun ε => (E (C ε)).some) (fun _ => .refl _) S.field
    (fun _ => rich (Θ.constants_le.trans S.le_field)) fun _ _ _ _ m => m
  have sub ε : U (C ε) ≤ S.field ⊔ ⨆ ε, (PartialFieldEmb.refl (U (C ε))).range := le_sup_of_le_right (le_iSup_of_le ε PartialFieldEmb.range_refl.ge)
  replace b ε : U (C ε) (B ε) := le_sup_right (a := S.field) (b ε)
  have all : (S.field ⊔ ⨆ ε, (PartialFieldEmb.refl (U (C ε))).range) X := ((S.field ⊔ ⨆ ε, (PartialFieldEmb.refl (U (C ε))).range).closed κ).closure_subset <|
    Metric.mem_closure_iff.2 fun ε e => ⟨_, sub _ (b ⟨ε, e⟩), (d ⟨ε, e⟩).trans (half_lt_self e)⟩
  refine E'.fixed_iff.2 ⟨all, fun h => eq_of_forall_dist_le fun ε e => ?_⟩
  lift ε to Set.Ioi (0 : ℝ) using e
  obtain ⟨g, tr⟩ := (ρ (C ε)).action.conjugate (U (C ε)).incl.toPoint ((E (C ε)).some (h.1 ε)).toSitedFieldEmbedding.toPoint fun _ _ _ m =>
    ((E (C ε)).some.fixed_iff.1 ((fixed _).le ((ρ _).fixed_action.le m))).2 _
  have eq : E' h (B ε) = S.act g (B ε) := (res h ε (b ε)).trans (by simpa [Acts.incl_action, b, ρ] using tr ((U (C ε)).toLin (B ε)))
  have := dist_triangle_right (E' h X) (S.act g X) (E' h (B ε))
  rw [(E' h).dist_eq all (sub _ (b ε)), eq, (S.act g).dist_eq m (hi _ (b ε)), inv g g.2] at this
  linarith [d ε]

def galExt : GalExt S.field S.LF Y.ker := S.act.galExt (fun _ _ h => S.faithful (h _)) S.fixed_all

theorem mem_of_rel (le : S.field ≤ N.field) (r : (z, c) ∈ S.rel N) : z ∈ S.group N := by
  obtain ⟨w, s⟩ := S.spread.surjective N (Y.real (-Y.pos c / 2))
  have t := mul_mem r (mul_mem s s)
  simp only [Prod.mk_mul_mk] at t
  have p : Y.pos (c * (Y.real (-Y.pos c / 2) * Y.real (-Y.pos c / 2))) = 0 := by simp
  refine (mul_mem_cancel_right ((mul_mem_iff (a := w) (S.index_dvd S.deg le)).2 .rfl)).1 (mem_fixers.2 fun _ _ X m n => ?_)
  rw [phase_eq ((Spread.rel_pos t).trans p), Spread.rel_act t (S.field_le_LF m) n]
  exact (S.act.fixed_apply.1 (S.le_fixed m)).2 _ p

section
variable (le : S.LF ≤ N.field)
include le

theorem existsUnique_rel (m : z ∈ S.group N) : ∃! c, (z, c) ∈ S.rel N := by
  refine existsUnique_of_exists_of_unique ?_ fun c d r s => div_eq_one.1 (S.faithful fun X m => by
    simpa [N.act.one_apply (le m)] using (Spread.rel_act (z := z / z) (c := c / d) (div_mem r s) m (le m)).symm)
  obtain ⟨w, r⟩ := S.spread.surjective N (Y.real (Z.pos z))
  have l := S.field_le_LF.trans le
  obtain ⟨g, e⟩ := S.galExt.conjugate (S.act (Y.real (Z.pos z))) ((N.act z).restrict le) fun _ _ X k => by
    rw [PartialFieldEmb.restrict_apply, ← Spread.rel_act r (S.field_le_LF k) (l k), act_fixingSubgroupOfFlow m k (l k), act_fixingSubgroupOfFlow (S.mem_of_rel l r) k (l k), Spread.rel_pos r, Y.pos_real]
  exact ⟨g * Y.real (Z.pos z), by simp [Y.mem_ker.1 g.2], fun _ _ X k _ => (e k).trans (S.act.apply_apply _ _ k)⟩

end

end Setup
end Maass.Legs.ReciprocityClassField.ClassField
