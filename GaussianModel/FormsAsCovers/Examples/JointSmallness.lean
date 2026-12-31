import GaussianModel.FormsAsCovers.ShtukaSquare.Main

noncomputable section
namespace FormsAsCovers.Blur.JointSmallnessExamples
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Equation Diagonal Different
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

variable [NeZero (2 * frank n - 2)]

theorem primes : ∃ᶠ q in atTop, ∃ (_ : Fact q.Prime) (ι : Fld n →+* ℚ_[q]), IsLarge ι :=
  ((Hodge.frequently_prime n).and_eventually (eventually_isLarge n Bridge.two_le)).mono fun _ ⟨⟨p, ⟨ι⟩⟩, h⟩ => ⟨p, ι, h ι⟩

omit [NeZero (2 * frank n - 2)] in
theorem fits {P : Type} [Fintype P] [DecidableEq P] {q : P → ℕ} [∀ p, Fact (q p).Prime] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective)
    {β : Set (Label n)} (h : β ∈ 𝓝 1) : ∃ U ∈ 𝓝 (1 : Label n), ∀ᶠ m in atTop, ∀ E ⊆ U, labels ι inj '' Different.level q (frank n) m * E ⊆ β := by
  obtain ⟨U, o, m, l⟩ := exists_open_nhds_one_mul_subset h
  refine ⟨U, o.mem_nhds m, ?_⟩
  have : labels ι inj ⁻¹' U ∈ 𝓝 1 := (o.preimage (continuous_labels ι inj)).mem_nhds (by simpa using m)
  exact (eventually_level this).mono fun _ k E e => (Set.mul_subset_mul (Set.image_subset_iff.2 k) e).trans l

end FormsAsCovers.Blur.JointSmallnessExamples
