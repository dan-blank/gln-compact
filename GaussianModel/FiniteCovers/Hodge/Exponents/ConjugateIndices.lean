import Mathlib.NumberTheory.NumberField.CMField
import GaussianModel.FiniteCovers.Assembly.CuspForms
import GaussianModel.FiniteCovers.Assembly.Reciprocity
import GaussianModel.FiniteCovers.CuspForms.InfinitesimalCharacter
import GaussianModel.RankTwo.Automorphic.EigenformExistence.Main

noncomputable section
namespace FiniteCoverTheory.Hodge.Exponents
open NumberField Filter Automorphic.Standard Automorphic.Vectors FiniteCoverTheory.Forms Statement.Covers
open GaussianFoundations (Flow Lin World)
open GaussianFoundations.Ideles (Class primeClass archIdele)
open LanglandsGroupTheory (Labels)
open Statement (HasExponents satake HasEigenvalues)
open ComplexEmbedding (conjugate)
open scoped Classical ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {f : RankTwoForms.Statement.Eigenform F} {s t μ : (F →+* ℂ) → ℂ} {η : Class F →ₜ* Circle} {τ : F →+* ℂ}

variable {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {Λ : Labels N F}
  {ι : QuaternionForms.WeilReal →ₜ* Z} {m : Z ⧸ Λ.group → ℂ} {d : ℕ} {g : Z}

variable (N ι) in
structure Usual : Prop where
  equipped : LanglandsGroupTheory.Equipped L
  absolute : LanglandsGroupTheory.IsAbsolute N
  inf : IsInfinite N ι

namespace Usual
variable (U : Usual N ι)
include U

theorem cover (Λ : Labels N F) (type : HasType η μ) : ∃ m, HasCover Λ ι η μ m :=
  exists_hasCover (((Join.represents_character U.equipped Θ η).absolute U.absolute).2 Λ) type

theorem pairs (h : ∀ σ, HasExponents f.φ σ (s σ) (t σ)) {ρ : Join.Unitary Λ.group d} (e : HasEigenvalues Λ ρ (satake f)) {ν}
    (w : HasExponentsOnCosets Λ ι (ρ · |>.1.trace) ν) (un : Unramified η) (cover : HasCover Λ ι η μ m) :
    ∑ c, (ν c).map (·, m c) = ∑ σ, Multiset.map (·, -μ σ) {-s σ, -t σ} := by
  obtain ⟨X, deep⟩ := exists_deep f
  obtain ⟨μ', type'⟩ := exists_type X.χ
  obtain ⟨m', cover'⟩ := U.cover Λ type'
  have map {I : Type} [Fintype I] (φ : ℂ × ℂ → ℂ) (u : I → Multiset _) : (∑ i, u i).map φ = ∑ i, (u i).map φ := map_sum (Multiset.mapAddMonoidHom φ) ..
  refine eq_of_lines <| .of_forall fun j => ?_
  have un : Unramified (η ^ j) := fun u m => by simp [un u m]
  have : ∑ c, (ν c).map (· + j * m c, m' c) = ∑ σ, Multiset.map (· + j * -μ σ, -μ' σ) {-s σ, -t σ} :=
    eq_of_lines <| (frequently_deep deep un).mono fun k deep => by
      simp only [map, Multiset.map_map]
      convert sum_twist U.inf h (LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩) e (ν := ν) (by simpa only [← Matrix.trace_eq_sum_roots_charpoly]) deep
        ((cover'.pow k).mul (cover.pow j)) using 3 <;> simp <;> ring
  simpa only [map, Multiset.map_map] using! congrArg (Multiset.map Prod.fst) this

theorem range_eq (un : Unramified η) (cover : HasCover Λ ι η μ m) (x) : (∃ c, m c = x) ↔ ∃ σ, -μ σ = x := by
  obtain ⟨f, -, -, -, h⟩ := exists_exponents (Automorphic.Existence.nonempty_eigenform F).some
  choose s t h using h
  obtain ⟨d, ρ, e⟩ := ((Join.represents_form U.equipped Θ f).absolute U.absolute).2 Λ
  obtain rfl : d = 2 := Join.dimension_eq e (by simp [satake])
  obtain ⟨ν, w, card⟩ := exists_hasExponentsOnCosets ι (Join.isChar_unitary ρ)
  have := congrArg (x ∈ Multiset.mapAddMonoidHom Prod.snd ·) (U.pairs h e w un cover)
  simp only [map_sum, Multiset.mem_sum] at this
  simpa [card, eq_comm (a := x)] using this

variable (Λ) in
theorem exists_label : ∃ label : Z ⧸ Λ.group ≃ (F →+* ℂ), ∀ {η μ m}, HasCover Λ ι η μ m → ∀ c, m c = -μ (label c) := by
  obtain ⟨η, μ, type, un, inj⟩ := exists_separating F
  obtain ⟨m, cover⟩ := U.cover Λ type
  choose label eq using fun c => (U.range_eq un cover _).1 ⟨c, rfl⟩
  refine ⟨.ofBijective label ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun σ => ?_, ?_⟩), fun {χ ν n} has c => ?_⟩
  · exact ((U.range_eq un cover _).2 ⟨σ, rfl⟩).imp fun c e => inj (neg_injective ((eq c).trans e))
  · rw [Embeddings.card, ← Λ.index, Fintype.card_eq_nat_card]; rfl
  obtain ⟨j, ne, un'⟩ := exists_unramified χ
  obtain ⟨k, sep⟩ := (eventually_all.2 fun σ => eventually_separates (j * n c, m c) (j * -ν σ, -μ σ)).exists
  obtain ⟨σ, e⟩ := (U.range_eq (η := χ ^ j * η ^ k) (fun u m => by simpa [un u m] using un' u m) ((has.pow j).mul (cover.pow k)) _).1 ⟨c, rfl⟩
  obtain ⟨a, b⟩ := Prod.mk.inj (sep σ (by simp at e ⊢; linear_combination -e))
  obtain rfl := inj (neg_injective ((eq c).trans b))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 ne) a

variable (Λ) in
def label := (U.exists_label Λ).choose

theorem label_spec : HasCover Λ ι η μ m → ∀ c, m c = -μ (U.label Λ c) := (U.exists_label Λ).choose_spec

theorem parameters (h : ∀ σ, HasExponents f.φ σ (s σ) (t σ)) {ρ : Join.Unitary Λ.group d} (e : HasEigenvalues Λ ρ (satake f)) (g : Z) (z) :
    (ρ (atCoset Λ ι g (unitExp z))).1.trace = unitaryExpCharacter (-s (U.label Λ g)) z + unitaryExpCharacter (-t (U.label Λ g)) z := by
  obtain ⟨η, μ, type, un, inj⟩ := exists_separating F
  obtain ⟨m, cover⟩ := U.cover Λ type
  obtain ⟨ν, w, -⟩ := exists_hasExponentsOnCosets ι (Join.isChar_unitary ρ)
  have map {I : Type} [Fintype I] (φ : ℂ × ℂ → ℂ) (u : I → Multiset _) : (∑ i, u i).map φ = ∑ i, (u i).map φ := map_sum (Multiset.mapAddMonoidHom φ) ..
  have pairs := U.pairs h e w un cover
  rw [← (U.label Λ).sum_comp] at pairs
  have := congrArg (fun u => (u.map fun x : ℂ × ℂ => unitaryExpCharacter x.1 z * Set.indicator {-μ (U.label Λ g)} 1 x.2).sum) pairs
  simp only [map, Multiset.map_map, Multiset.sum_sum, Function.comp, Multiset.sum_map_mul_right, U.label_spec cover] at this
  exact (w g z).trans (by simpa [inj.eq_iff, waves_apply, Set.indicator_apply, Pi.single_apply] using this)

end Usual
end FiniteCoverTheory.Hodge.Exponents
