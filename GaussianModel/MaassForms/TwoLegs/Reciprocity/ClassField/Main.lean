import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Conjugation
import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.ExactFrobenius
import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Adeles
import GaussianModel.MaassForms.TwoLegs.Ideles.PrimeIdeles

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
open GaussianFoundations.Ideles (Place Onto pnorm primeClass U)

variable (F : Type) [Field F] [NumberField F] (ℓ : ℕ)

def IdeleClassesModUnitsAtPrime : Flow := Ideles.quotient (Frobenius.units F ℓ) Frobenius.isCompact_units.isClosed fun _ m => Ideles.pos_of_U (Frobenius.units_le m)

def toZ : Onto F (IdeleClassesModUnitsAtPrime F ℓ) := Ideles.toQuotient ..

variable {F ℓ}

theorem toZ_eq_one {c} : (toZ F ℓ).map c = 1 ↔ c ∈ unitsAt F ℓ := Ideles.toQuotient_eq_one

theorem units_near {V} (o : V ∈ 𝓝 1) : ∀ᶠ p : Nat.Primes in cofinite, ∀ c, ∀ u ∈ unitsAt F p, (toZ F ℓ).map (c * u) / (toZ F ℓ).map c ∈ V :=
  (Motives.eventually_primes_iff.2 (AutomorphicFormDictionary.eventually_unitsAt ((map_continuous (toZ F ℓ).map).tendsto' 1 1 (map_one _) o))).mono fun _ h c u m => by
    rw [← map_div, mul_div_cancel_left]; exact h m

variable (ℓ) in
theorem Maps.exists_norms (m : Maps F) : ∃ n : Norms (toZ F ℓ) (toZ ℚ ℓ), (∀ c, n.bar ((toZ F ℓ).map c) = (toZ F ℓ).map (m.bar c)) ∧
    ∀ c, n.norm ((toZ F ℓ).map c) = (toZ ℚ ℓ).map (m.norm c) := by
  obtain ⟨bar, b⟩ := (toZ F ℓ).exists_factor ((toZ F ℓ).map.comp m.bar) fun c h => toZ_eq_one.2 (m.bar_units _ _ (toZ_eq_one.1 h))
  obtain ⟨norm, n⟩ := (toZ F ℓ).exists_factor ((toZ ℚ ℓ).map.comp m.norm) fun c h => toZ_eq_one.2 (m.norm_units _ _ (toZ_eq_one.1 h))
  obtain ⟨incl, i⟩ := (toZ ℚ ℓ).exists_factor ((toZ F ℓ).map.comp m.incl) fun c h => toZ_eq_one.2 (m.incl_units _ _ (toZ_eq_one.1 h))
  have all := (toZ F ℓ).surjective
  refine ⟨⟨m.two, bar, norm, incl, all.forall.2 (by simp [b, m.bar_bar]), all.forall.2 (by simp [b, m.pos_bar]), all.forall.2 (by simp [n, m.pos_norm]),
    all.forall.2 (by simp [b, n, i, m.incl_norm]), fun t => by simpa [m.incl_real] using i (Ideles.real ℚ t),
    fun V o => (units_near o).mono fun p h 𝔭 𝔮 ne x y => ?_, fun V o => (units_near o).mono fun p h 𝔭 v x y => ?_⟩, b, n⟩
  · obtain ⟨u, k, e⟩ := m.bar_split ne x y
    simpa [b, e] using h (primeClass 𝔮) u k
  · obtain ⟨u, k, e⟩ := m.norm_split x y
    simpa [n, e] using h (primeClass v) u k

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {div : Place F → L.Div} {div₀ : Place ℚ → L.Div} {Z : Flow} {N : Cover Θ Z}

variable [HasCopies L] (S : Setup Θ (toZ F ℓ) div)

theorem part_three (m : Maps F) : IsGaloisExt Θ.field S.LF ∧ (S.LF ≤ N.field →
    (∀ γ ∉ S.group N, ∀ z c, (z, (toZ F ℓ).map c) ∈ S.rel N → (γ * z * γ⁻¹, (toZ F ℓ).map (m.bar c)) ∈ S.rel N) ∧
    ∀ t, (Z.real t, (toZ F ℓ).map (Ideles.real F t)) ∈ S.rel N) := (m.exists_norms ℓ).elim fun n e =>
  ⟨S.isGalois n, fun le => ⟨fun _ out _ c r => e.1 c ▸ S.conj_rel n le out r, fun t => ((toZ F ℓ).map_real t).symm ▸ S.flow_rel n le t⟩⟩

theorem exists_level (m : Maps F) (le : S.LF ≤ N.field) {M : ℕ} (n : M ≠ 0) : ∃ (Z' : Flow) (E : Cover Θ Z') (h : Z.Hom Z'), Z'.Lie ∧ Restricts N E h.1 ∧
    ((S.group N).map h.1.1).index = 2 ∧ (∀ z, h z = 1 ↔ ∃ u ∈ U F M, (z, (toZ F ℓ).map u) ∈ S.rel N) ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, E.field X ↔ S.LF X ∧ ∀ u ∈ U F M, S.act ((toZ F ℓ).map u) X = X := by
  have closed : IsClosed (↑(Frobenius.units F ℓ ⊔ U F M) : Set (Cl F)) := by
    rw [Subgroup.mul_normal]; exact (Frobenius.isCompact_units.mul Ideles.isCompact_U).isClosed
  have zero c (m : c ∈ Frobenius.units F ℓ ⊔ U F M) := Ideles.pos_of_U (sup_le Frobenius.units_le (Ideles.U_le (one_dvd M)) m)
  obtain ⟨V, o, lie⟩ := Ideles.lie_quotient (closed := closed) (zero := zero) n le_sup_right
  obtain ⟨f, e⟩ := (toZ F ℓ).exists_factor (Ideles.toQuotient _ closed zero).map fun c m => Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_left (toZ_eq_one.1 m))
  let g := f.comp (S.artinHom le)
  let T := g.ker.map (S.group N).subtype
  have sub : T ≤ S.group N := Subgroup.map_subtype_le _
  have mem z : z ∈ T ↔ ∃ u ∈ U F M, (z, (toZ F ℓ).map u) ∈ S.rel N := by
    refine ⟨?_, fun ⟨u, m, r⟩ => ⟨⟨z, S.mem_of_rel (S.field_le_LF.trans le) r⟩,
      (congrArg f (S.art_eq_of_mem_rel le r)).trans ((e u).trans (Ideles.toQuotient_eq_one.2 (Subgroup.mem_sup_right m))), rfl⟩⟩
    rintro ⟨z, k, rfl⟩
    obtain ⟨c, eq⟩ := (toZ F ℓ).surjective (S.art N z)
    obtain ⟨v, a, u, b, rfl⟩ := Subgroup.mem_sup.1 (Ideles.toQuotient_eq_one.1 ((e c).symm.trans ((congrArg f eq).trans k)))
    exact ⟨u, b, by simpa [← eq, toZ_eq_one.2 a] using S.rel_artinMap le z.2⟩
  have : T.Normal := ⟨fun z k γ => by
    obtain ⟨u, a, r⟩ := (mem z).1 k
    by_cases i : γ ∈ S.group N
    · exact (mem _).2 ⟨u, a, S.art_eq_of_mem_rel le r ▸ S.artin_conj_of_mem le i (sub k) ▸ S.rel_artinMap le ((conj_mem_iff (S.index le)).2 (sub k))⟩
    · exact (mem _).2 ⟨_, m.bar_level M u a, ((part_three S m).2 le).1 γ i z u r⟩⟩
  have ker : T ≤ Z.ker := fun z k => ((mem z).1 k).elim fun u ⟨a, r⟩ => by simp [Spread.rel_pos r, Ideles.pos_of_U a]
  let h := Z.toQuotient T ((isClosed_fixingSubgroupOfFlow N S.field).isClosedMap_subtype_val _ (isClosed_singleton.preimage (map_continuous g))) ker
  have one z : h z = 1 ↔ z ∈ T := Flow.toQuotient_eq_one ..
  obtain ⟨E, field, act⟩ := N.exists_quotient h
  refine ⟨_, E, h, ⟨_, map_one h ▸ h.isOpenMap.image_mem_nhds ((S.isOpen_group le).isOpenMap_subtype_val.image_mem_nhds ((map_continuous g).tendsto' 1 1 (map_one g) o)),
    fun H k => ?_⟩, ⟨fun _ _ _ m => (field.1 m).1, h.surjective, h.pos_map, act⟩, ?_, fun z => (one z).trans (mem z), fun {_ _ X} => field.trans ⟨fun ⟨a, b⟩ => ?_, ?_⟩⟩
  · have up {z} (m : h z ∈ H) : ∃ i : z ∈ S.group N, g ⟨z, i⟩ ∈ V := by
      obtain ⟨_, ⟨(y : S.group N), v, rfl⟩, eq⟩ := k m
      obtain ⟨t, (a : g t = 1), b⟩ := (one (y.1⁻¹ * z)).1 (by simp [eq])
      obtain rfl := mul_eq_of_eq_inv_mul b
      exact ⟨(y * t).2, show g (y * t) ∈ V by rwa [map_mul, a, mul_one]⟩
    exact H.eq_bot_iff_forall.2 (h.surjective.forall.2 fun z m => (one z).2 ⟨⟨z, (up m).1⟩,
      (lie (((H.comap h.1.1).subgroupOf _).map g.1) fun _ ⟨y, m, e⟩ => e ▸ (up m).2).le ⟨⟨z, (up m).1⟩, m, rfl⟩, rfl⟩)
  · rw [Subgroup.index_map_eq _ h.surjective fun z k => sub ((one z).1 k), S.index_fixingSubgroupOfFlow S.deg (S.field_le_LF.trans le), m.two]
  · have l : S.LF X := mem_of_fixingSubgroupOfFlow le_classField le a fun z k p => b z ((one z).2 ((mem z).2 ⟨1, one_mem _, by simpa,
      fun _ _ X a b => by simpa [phase_eq p, Acts.one_apply, a] using k _ X a b⟩))
    exact ⟨l, fun u k => (S.spread.surjective N _).elim fun z r => (Spread.rel_act r l a).symm.trans (b z ((one z).2 ((mem z).2 ⟨u, k, r⟩)))⟩
  · exact fun ⟨a, b⟩ => ⟨le a, fun z k => ((mem z).1 ((one z).1 k)).elim fun u ⟨k, r⟩ => (Spread.rel_act r a (le a)).trans (b u k)⟩

end Maass.Legs.ReciprocityClassField.ClassField
