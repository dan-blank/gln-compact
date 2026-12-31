import GaussianModel.FormsAsCovers.HallTheorem.Gluing.MarriageTheorem
import GaussianModel.Cohomology.Field.Saturated
import GaussianModel.Cohomology.Rank.Defs

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter GaussianFoundations GaussianFoundations.Laurent Finset
open RamanujanBound (IsHard)
variable {R U V W N N' I J ι κ μ : Type} [OpField R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] {S : Set Site}

variable (R S) in
abbrev Far : Type := lying R Sᶜ

theorem eventually_commute (x : R) : ∀ᶠ S in Site.large, ∀ a : Far R S, Commute x a :=
  let ⟨_, c, l⟩ := exists_lies x; (Site.eventually_subset c).mono fun S h a => Apart.commute ⟨S, l.mono h, a.2⟩

variable (R V) in
def HasCountableDualBasis : Prop := ∃ (b : ℕ → V) (φ : V →ₗ[R] ℕ →₀ R), ∀ v, Finsupp.linearCombination R b (φ v) = v

theorem countableDualBasis_iff : HasCountableDualBasis R V ↔ Module.Projective R V ∧ ∃ s : Set V, s.Countable ∧ Submodule.span R s = ⊤ := by
  refine ⟨fun ⟨b, φ, h⟩ => ⟨.of_split φ (Finsupp.linearCombination R b) (LinearMap.ext h), _, Set.countable_range b, ?_⟩, fun ⟨_, s, c, h⟩ => ?_⟩
  · rw [← Finsupp.range_linearCombination]; exact eq_top_iff.2 fun v _ => ⟨_, h v⟩
  obtain ⟨b, l⟩ := Set.countable_iff_exists_subset_range.1 c
  obtain ⟨φ, e⟩ := (Finsupp.linearCombination R b).exists_rightInverse_of_surjective (by
    rw [Finsupp.range_linearCombination]; exact top_unique (h ▸ Submodule.span_mono l))
  exact ⟨b, φ, fun v => congr($e v)⟩

variable (R V) in
theorem countableDualBasis [f : Module.Finite R V] [Module.Projective R V] : HasCountableDualBasis R V := let ⟨s, h⟩ := f.1; countableDualBasis_iff.2 ⟨‹_›, _, s.countable_toSet, h⟩

open Classical in
variable (V) in
def spect : R →+ V →ₗ[R] V :=
  if h : HasCountableDualBasis R V then .mk' (fun a => Finsupp.linearCombination R (a • h.choose) ∘ₗ h.choose_spec.choose) fun _ _ => by
    ext; simp [Finsupp.linearCombination_apply, add_smul]
  else 0

theorem HasCountableDualBasis.exists (h : HasCountableDualBasis R V) : ∃ (b : ℕ → V) (φ : V →ₗ[R] ℕ →₀ R), (∀ v, ∑ i ∈ (φ v).support, φ v i • b i = v) ∧
    ∀ (a : R) v, spect V a v = ∑ i ∈ (φ v).support, φ v i • a • b i := ⟨_, _, h.choose_spec.choose_spec, fun _ _ => by simp only [spect, h, dite_true]; rfl⟩

theorem HasCountableDualBasis.one (h : HasCountableDualBasis R V) (v : V) : spect V (1 : R) v = v := by obtain ⟨b, φ, h, e⟩ := h.exists; simp [e, h]

theorem HasCountableDualBasis.vector (h : HasCountableDualBasis R V) (v : V) : ∀ᶠ S in Site.large, ∀ a : Far R S, spect V a.1 v = a.1 • v := by
  obtain ⟨b, φ, h, e⟩ := h.exists
  filter_upwards [eventually_countable_forall.2 fun i => eventually_commute (φ v i)] with S c a
  conv_rhs => rw [← h v]
  simp [e, smul_sum, smul_smul, (c _ a).eq]

variable (S) in
def Fixed (f : V →ₗ[R] W) : Prop := ∀ (a : Far R S) v, f (spect V a.1 v) = spect W a.1 (f v)

variable (R V S) in
def Acts : Prop := ∀ (a b : Far R S) v, spect V b.1 (spect V a.1 v) = spect V (a.1 * b.1) v

theorem HasCountableDualBasis.acts (h : HasCountableDualBasis R V) : ∀ᶠ S in Site.large, Acts R V S := by
  obtain ⟨b, φ, -, e⟩ := h.exists
  filter_upwards [eventually_countable_forall.2 fun i => h.vector (b i)] with S c a a' v
  simp [e _ v, c, mul_smul]

variable [IsHard (lin R)] [Saturated R]

variable [Module.Finite R U] [Module.Projective R U] [Module.Finite R V] [Module.Projective R V] [Module.Finite R N] [Module.Projective R N]
  [Module.Finite R N'] [Module.Projective R N'] [Fintype J] (a : J → U →ₗ[R] V) (b : J → N →ₗ[R] N') (c : U →ₗ[R] N')

end GaussianCohomology.Family.Smooth
