import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Cells
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.ThetaDivisibility
import GaussianModel.FormsAsCovers.Examples.JointSmallness
import GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.GeneratedSquare

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Equation Diagonal Different
open Grand.Variety (late)
open scoped Pointwise
variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]

structure Setup extends Choice L n where
  [countable : Countable 𝔾]
  le : 𝔾 ≤ special n
  dense : (special n : Set (GL (Fin n) 𝔸)) ⊆ closure 𝔾
  uniform : M.X.geometry.Uniform (ℕ → 𝔾) ((frank n * frank n : ℕ) + 2)
  settles : NearlyContainsFixedTheta γ
  generated : Q.IsGenerated
  ratios : (Q.square mem).HasRatios
  monomials : (Q.square mem).HasMonomials
  divides : ∃ a : ℕ, ∀ᶠ g : 𝔾 in 𝓝 1, ∀ t > 0, ∃ u ∈ sec M.X.Lim (a * t - t),
    HodgeSquare.theta M γ (a * t) = UltraPower.map late (M.acts.hom g) (HodgeSquare.theta M γ t) * u
  (𝔎 H : Type)
  ℒ : ℕ → Type
  [group : Group 𝔎]
  [group' : Group H]
  [order : ∀ m, Preorder (ℒ m)]
  [bot : ∀ m, OrderBot (ℒ m)]
  [directed : ∀ m, IsDirectedOrder (ℒ m)]
  [levels : ∀ m, Countable (ℒ m)]
  ι : H →* 𝔾
  incl : H →* 𝔎
  uniform' : letI := MulSemiringAction.compHom M.X.Lim (ι.compLeft ℕ); M.X.geometry.Uniform (ℕ → H) ((frank n * frank n : ℕ) + 2)
  cells : ∀ U ∈ 𝓝 1, ∃ (m : ℕ) (𝓒 : Cells n 𝔎 (ℒ m)), 𝓒.set ⊥ ⊆ U ∧ (∃ U' ∈ 𝓝 1, U' ∩ Subtype.val ⁻¹' special n ⊆ 𝓒.set ⊥) ∧ (∀ g l, ∃ h, g⁻¹ * incl h ∈ 𝓒.cell l) ∧
    (∀ h, (𝓒.label (incl h)).1 = ι h) ∧ 𝓒.E.Nonempty ∧ Subtype.val '' 𝓒.E ⊆ closure 𝔾 ∧ Tendsto (fun l => 𝓒.label '' 𝓒.cell l) atTop (𝓝 1).smallSets ∧
      ∃ C, 𝓒.IsSmall (Q.square mem) C

attribute [instance] Setup.countable Setup.group Setup.group' Setup.order Setup.bot Setup.directed Setup.levels

variable {L n}

def Setup.IsThick (c : Setup L n) : Prop := ∀ U ∈ 𝓝 1, c.square.IsThick (U ∩ Subtype.val ⁻¹' special n)

set_option maxHeartbeats 1600000

theorem exists_divides {𝓖 : Setting L n} {𝔾 V stable A} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {a}
    (le : 𝔾 ≤ special n) (h : IsTrue (S := Q.square mem) a 𝓖 M.x γ (𝔾.subgroupOf (Label n)))
    (facts : @Skoda.Facts L _ _ n _ _ (Q.square mem) 𝓖 (Op (ground 𝓖).k.lin) _ Q.consts) : ∃ a : ℕ, ∀ᶠ g : 𝔾 in 𝓝 1, ∀ t > 0, ∃ u ∈ sec M.X.Lim (a * t - t),
      HodgeSquare.theta M γ (a * t) = UltraPower.map late (M.acts.hom g) (HodgeSquare.theta M γ t) * u := by
  obtain ⟨a, near⟩ := @eventually_divides L _ _ n _ _ _ _ _ _ _ Q.consts _ _ _ _ h facts
  let i (g : 𝔾) : Label n := ⟨g, special_le (le g.2), absDet_special _ (le g.2)⟩
  have sec {φ : ℕ → V} (m : ∀ i, (φ i).1 ∈ thetas n) {t} (p : 0 ≤ t) : HodgeSquare.theta M φ t ∈ sec M.X.Lim t :=
    M.X.tower.scalar_mem ((approx_nonneg (t := fun _ : Unit => t) fun _ => p).mono fun j p => (M.scalars (p ())).ge ⟨_, Set.smul_mem_smul_set (m j), rfl⟩)
  refine ⟨a, ((Continuous.tendsto (f := i) (continuous_subtype_val.subtype_mk _) 1).eventually near).mono fun g near t p => ?_⟩
  obtain ⟨φ, eq, div⟩ := near g.2
  obtain ⟨s, ms, div⟩ := div t p
  have act (j) : (φ j).1 ∈ thetas n := have m := mem j; eq j ▸ ⟨m.1.act _, by simpa using m.2.1, by rw [Test.integral_act, (i g).2.2, one_smul, m.2.2]⟩
  have : UltraPower.map late (M.acts.hom g) (HodgeSquare.theta M γ t) = HodgeSquare.theta M φ t := (UltraPower.map_mk ..).trans <| congrArg _ <| funext fun j =>
    (M.hom_x ..).trans (congrArg _ (Subtype.ext ((smul_comm g.1 (_ : ℝ) _).trans (congrArg _ (eq j).symm))))
  have cancel (s s') (e : s + s' = 0) : HodgeSquare.theta M φ s * HodgeSquare.theta M φ s' = 1 := by rw [← AddChar.map_add_eq_mul, e, AddChar.map_zero_eq_one]
  refine ⟨HodgeSquare.theta M φ (-t) * HodgeSquare.theta M γ (a * t), M.X.tower.mem_of_rat fun e pe => M.X.tower.saturated_Γ _ ?_,
    by rw [this, ← mul_assoc, cancel _ _ (by simp), one_mul]⟩
  have key := descend (T := e () + a * t) (hasImage Q mem) (sec mem (t := a * t) (by positivity)) (sec act p.le) ms (by positivity) div (by simpa using pe ())
  replace key := bot_unique ((M.X.geometry.G.map_le (M.X.geometry.act (HodgeSquare.theta M φ (-t))) ..).trans key.le)
  change M.X.geometry.G (M.X.geometry.times _ _) (M.X.geometry.times _ _) = 0 at key
  rw [← Space.times_mul, ← Space.times_mul, cancel _ _ (by simp), Space.times_one, add_sub_cancel_right, add_sub_assoc, add_comm] at key
  exact key

theorem exists_primes : ∃ (q : Bool → ℕ) (_ : ∀ p, Fact (q p).Prime) (ι : ∀ p, Fld n →+* ℚ_[q p]), q.Injective ∧ (∀ p, IsLarge (ι p)) ∧
    ∀ p, (latticeDenominator n : NumberField.RingOfIntegers (Fld n)) ∉ (exists_place (ι p)).choose.asIdeal := by
  let S := {q | ∃ (_ : Fact q.Prime) (ι : Fld n →+* ℚ_[q]), IsLarge ι}
  have : Infinite S := (Nat.frequently_atTop_iff_infinite.1 (JointSmallnessExamples.primes (n := n))).to_subtype
  choose prime ι large using fun q : S => q.2
  have inj : Function.Injective fun q => (exists_place (ι q)).choose := fun a b => not_imp_not.1 fun ne => place_ne _ _ (Subtype.coe_ne_coe.2 ne)
  obtain ⟨a, x, b, y, ne⟩ := ((Ideal.finite_factors (I := .span {(latticeDenominator n : NumberField.RingOfIntegers (Fld n))}) (by simpa using latticeDenominator_ne_zero n)).preimage
    inj.injOn).infinite_compl.nontrivial
  exact ⟨fun p => (cond p b a).1, fun _ => prime _, fun _ => ι _, Bool.injective_iff.2 (Subtype.coe_ne_coe.2 ne), fun _ => large _,
    Bool.forall_bool.2 ⟨mt Ideal.dvd_span_singleton.2 x, mt Ideal.dvd_span_singleton.2 y⟩⟩

abbrev restrict {𝓖 : Setting L n} {𝔾 V stable A} (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A) {H : Type} [Group H] (r : H →* 𝔾) : M.X.Acts H :=
  ⟨(M.acts.hom <| r ·), by simpa using M.acts.one, by simp [M.acts.mul], fun _ => M.acts.const _, fun _ => M.acts.above _⟩

end FormsAsCovers.Blur.ModuleRanks
