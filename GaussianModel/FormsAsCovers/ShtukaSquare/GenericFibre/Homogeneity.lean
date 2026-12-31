import GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Shtuka
import GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Main

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open Grand NumberField FormsAsCovers.Blur.True
open GaussianFoundations (Lin World)
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Ideles (Place)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {v v' : Place (Fld n)}

omit [NeZero n] in
theorem two_le : 2 ≤ frank n := by have := NeZero.ne (2 * frank n - 2); omega

variable (L) in
theorem uniform_at (ne : v ≠ v') (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (good' : (latticeDenominator n : 𝓞 (Fld n)) ∉ v'.asIdeal) :
    ∃ T' : Set (GL (Fin n) 𝔸), T'.Countable ∧ T' ⊆ Periods.group v v' ∧ ∀ 𝓖 : Setting L n, ∃ T : Set (Test (Fin n) ℝ), T.Countable ∧
      ∀ {𝓔 𝔾 V stable A} (M : HodgeModel 𝓔 𝓖 𝔾 V stable A) [Countable 𝔾], 𝔾 ≤ linearGL n → (∀ g ∈ 𝔾, 𝔸.absDet g = 1) → Suits 𝓖 𝔾 → T ⊆ V → T' ⊆ 𝔾 →
        ∀ {H : Type} [Group H] [acts : M.X.Acts H] (r : H → 𝔾), (∀ g, acts.hom g = M.acts.hom (r g)) → (∀ g : 𝔾, g.1 ∈ Periods.group v v' → g ∈ Set.range r) →
          M.X.geometry.Uniform (ℕ → H) ((frank n * frank n : ℕ) + 2) := by
  obtain ⟨T', c', sub, gen⟩ := Periods.generates_at L two_le ne good good'
  refine ⟨T', c', sub, fun 𝓖 => ?_⟩
  obtain ⟨T, c, gen⟩ := gen 𝓖
  obtain ⟨S, k, enough⟩ := exists_enough 𝓖
  refine ⟨T ∪ S, c.union k, fun {_ 𝔾 V _ _} M _ lin det suits l l' H _ _ r eq onto => ?_⟩
  have := M.countable
  rw [Set.union_subset_iff] at l
  obtain ⟨_, ⟨link⟩⟩ := exists_link M two_le lin det suits (enough V l.2) r eq fun C γ act w t e ε σ a b c d p u m => by
    obtain ⟨g, h⟩ := gen V 𝔾 C γ l.1 l' act a b c d p u m
    choose s e using fun i => onto ⟨(g i).1.1, (g i).2⟩ (g i).1.2
    exact ⟨s, by simpa only [e] using h⟩
  exact link.uniform

variable (L n) in
theorem uniform : ∃ T' : Set (GL (Fin n) 𝔸), T'.Countable ∧ T' ⊆ special n ∧ ∀ 𝓖 : Setting L n, ∃ T : Set (Test (Fin n) ℝ), T.Countable ∧
    ∀ {𝓔 𝔾 V stable A} (M : HodgeModel 𝓔 𝓖 𝔾 V stable A) [Countable 𝔾], 𝔾 ≤ linearGL n → (∀ g ∈ 𝔾, 𝔸.absDet g = 1) → Suits 𝓖 𝔾 → T ⊆ V → T' ⊆ 𝔾 →
      M.X.geometry.Uniform (ℕ → 𝔾) ((frank n * frank n : ℕ) + 2) := by
  have := RamanujanBound.Cusp.infinite_places (Fld n)
  obtain ⟨v, good, v', good', ne⟩ : {v : Place (Fld n) | (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal}.Nontrivial :=
    ((Ideal.finite_factors (I := .span {(latticeDenominator n : 𝓞 (Fld n))}) (by simpa using latticeDenominator_ne_zero n)).subset fun _ => Ideal.dvd_span_singleton.2).infinite_compl.nontrivial
  obtain ⟨T', c, sub, h⟩ := uniform_at L ne good good'
  exact ⟨T', c, fun _ m => (Periods.mem_group.1 (sub m)).imp fun _ h => ⟨h.1.1, h.2⟩, fun 𝓖 => (h 𝓖).imp fun _ =>
    And.imp_right fun h _ _ _ _ _ M _ lin det suits l l' => h M lin det suits l l' id (fun _ => rfl) fun g _ => ⟨g, rfl⟩⟩

end FormsAsCovers.Blur.Bridge
