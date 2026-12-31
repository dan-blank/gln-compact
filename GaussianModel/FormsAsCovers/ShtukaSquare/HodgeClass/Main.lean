import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Legs
import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.WideFunctions
import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Unit
import GaussianModel.AllRanks.DegreeOnePrimes.Mertens
import GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology NumberField
open GaussianFoundations.Ideles (Place)
variable {n a : ℕ} [HasField n] {c : Chain n} {w s t : ℝ}

variable (n) in
theorem frequently_prime : ∃ᶠ q in atTop, ∃ _ : Fact q.Prime, Nonempty (Fld n →+* ℚ_[q]) :=
  Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite.frequently ((FPrime.frequently_splits (F := Fld n)).mono fun q h =>
    ⟨⟨q.2⟩, ⟨(h.exists_hom (IsAlgClosed.lift (R := ℚ) (S := Fld n)).toRingHom).choose⟩⟩)

theorem IsGeneric.hasSum_height (h : IsGeneric c) (z : a ≠ 0) : HasSum (fun j => divisor c (term n a j)) (height a c) := (h.hasHeight z).summable.hasSum

theorem IsGeneric.abs_divisor_le (h : IsGeneric c) (z : a ≠ 0) (φ : Test (Fin n) ℝ) : |divisor c φ| ≤ 3 * cost n a * φ.sobolev (n + a) * height a c :=
  (h.hasHeight z).abs_divisor_le φ

theorem IsProper.divisor_fmirror (h : IsProper c) (φ) : divisor c.fieldMirror φ = divisor c (Test.realPartFourierTransform φ) := by
  rw [← divisor_act _ (twist n), twist_fmirror, h.divisor_mirror, Test.fmirror_eq']

theorem IsProper.height_fmirror (h : IsProper c) (a) : height a c.fieldMirror = height a c := tsum_congr fun j => by
  rw [h.divisor_fmirror, Test.fmirror_eq, mirror_term, term, mirror_spread (by positivity), mirror_bell, spread, smul_comm, smul_add (twist n), smul_comm (twist n),
    twist_widen_bell (by positivity), twist_widen_bell (by positivity)]

theorem omega_fmirror (c : Chain n) : omega c.fieldMirror = omega c.mirror := by rw [omega, fmirror_eq, period_act]; simp [omega]

variable (n) in
theorem eventually_halves (two : 2 ≤ frank n) (p : 0 < w) (α : Type) [Fintype α] : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]), ∀ a ≠ 0,
    ∀ c : α → Chain n, (∀ j, IsGeneric (c j)) → ∃ i, ∀ j, height a (neighbour ι i • c j) ≤ w * height a (c j) := by
  filter_upwards [eventually_card_le n two p (δ := (Fintype.card α + 1 : ℝ)⁻¹) (by positivity)] with q k _ ι a z c h
  exact exists_of_card_le fun j => k ι a _ ((h j).hasHeight z) (h j).fixed ((h j).anomaly _) ((h j).anomaly' _)

variable (n) in
theorem exists_halving (two : 2 ≤ frank n) (p : 0 < w) (S : Finset (Place (Fld n))) : ∃ (q : ℕ) (T : Finset (RamanujanBound.Cusp.GA (frank n) (Fld n))), q.Prime ∧ (∀ v ∈ S, ↑q ∉ v.asIdeal) ∧
    (∀ g ∈ T, g.det = 1 ∧ RamanujanBound.Cusp.compArch g = 1 ∧ ∀ v, ↑q ∉ v.asIdeal → RamanujanBound.Cusp.comp v g = 1) ∧
    ∀ a ≠ 0, ∀ c c' : Chain n, IsGeneric c → IsGeneric c' → ∃ g ∈ T, height a (resGL n g • c) ≤ w * height a c ∧ height a (resGL n g • c') ≤ w * height a c' := by
  classical
  obtain ⟨q, ⟨prime, ⟨ι⟩⟩, k, o⟩ := ((frequently_prime n).and_eventually ((eventually_halves n two p (Fin 2)).and (S.eventually_all.2 fun v _ => eventually_notMem v))).exists
  choose g e u using exists_special ι
  refine ⟨q, .image g .univ, prime.out, fun v m => o v m prime.out, Finset.forall_mem_image.2 fun i _ => u i, fun a z c c' h h' => ?_⟩
  obtain ⟨i, k⟩ := k ι a z ![c, c'] (Fin.forall_fin_two.2 ⟨h, h'⟩)
  exact ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ i), e i ▸ ⟨k 0, k 1⟩⟩

theorem exists_translates (two : 2 ≤ frank n) (z : a ≠ 0) (p : 0 < w) (φ : Test (Fin n) ℝ) : ∃ T : Finset (GL (Fin n) 𝔸),
    (∀ g ∈ T, g ∈ linearGL n ∧ absDet g = 1) ∧ ∀ c : Chain n, IsGeneric c → ∃ g ∈ T, |divisor c (g • φ)| ≤ w * height a c := by
  classical
  obtain ⟨C, l⟩ := exists_gt (max (3 * cost n a * φ.sobolev (n + a)) 0)
  obtain ⟨l, pos⟩ := max_lt_iff.1 l
  obtain ⟨q, ⟨_, ⟨ι⟩⟩, k⟩ := ((frequently_prime n).and_eventually (eventually_halves n two (div_pos p pos) Unit)).exists
  refine ⟨.image (fun i => (neighbour ι i)⁻¹) .univ, Finset.forall_mem_image.2 fun i _ => ⟨inv_mem (embed_mem ..), by simp⟩, fun c h => ?_⟩
  obtain ⟨i, k⟩ := k ι a z (fun _ => c) fun _ => h
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
  have := height_nonneg a (neighbour ι i • c)
  rw [← divisor_act c (neighbour ι i), smul_inv_smul]
  grw [((h.hasHeight z).act _).abs_divisor_le, l, k ()]; exact le_of_eq (by field_simp)

variable (n) in
theorem exists_row (two : 2 ≤ frank n) (z : a ≠ 0) (p : 0 < w) (hs : 0 < s) (ht : 0 < t) : ∃ Φ : Finset (Test (Fin n) ℝ),
    (∀ φ ∈ Φ, IsTheta φ ∧ φ 0 = s ∧ ∫ x, φ x = t) ∧ ∀ c : Chain n, IsGeneric c → ∃ φ ∈ Φ, divisor c φ ≤ w * height a c := by
  classical
  obtain ⟨φ, h, u, v⟩ := exists_theta (HasField.pos n).ne' hs ht
  obtain ⟨T, m, k⟩ := exists_translates two z p φ
  exact ⟨T.image (· • φ), Finset.forall_mem_image.2 fun g i => ⟨h.act g, by simpa, by rw [Test.integral_act, (m g i).2, one_smul, v]⟩, fun c h =>
    have ⟨g, i, k⟩ := k c h; ⟨_, Finset.mem_image_of_mem _ i, le_of_abs_le k⟩⟩

variable (n) in
theorem exists_simplex : ∃ ψ : Fin (frank n) → Test (Fin n) ℝ, (∀ i, ψ i 0 = 0 ∧ ∫ x, ψ i x = 1 ∧ HasCompactSupport (ψ i) ∧ ∀ x, 0 ≤ ψ i x) ∧
    ∀ a ≠ 0, ∃ C, ∀ c : Chain n, IsGeneric c → ∀ R ≥ 1,
      |(⨅ i, c.G (spread R (ψ i))) - omega c.mirror| ≤ C * height a c / R ∧ |(⨅ i, c.G (Test.realPartFourierTransform (spread R (ψ i)))) - omega c| ≤ C * height a c / R := by
  obtain ⟨ψ, b, miss⟩ := exists_bumps n
  refine ⟨ψ, b, fun a z => ?_⟩
  obtain ⟨C, max⟩ := Finite.exists_le fun i => 2 * cost n a * (ψ i).sobolev (n + a)
  have k {c : Chain n} (h : IsGeneric c) {R} (l : 1 ≤ R) : |(⨅ i, c.G (spread R (ψ i))) - omega c.mirror| ≤ C * height a c / R := by
    have p := one_pos.trans_le l
    have e (i) : c.G (spread R (ψ i)) = omega c.mirror + divisor c (spread R (ψ i)) := by rw [h.G_eq, integral_spread p]; simp [(b i).1, (b i).2.1]
    have m (i) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (max i) (height_nonneg a c)) p.le
    obtain ⟨i, o⟩ := miss c h.proper h.fixed
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
    refine ⟨le_ciInf fun i => ?_, Finite.ciInf_le_of_le i ?_⟩
    · linarith [e i, m i, (h.hasHeight z).le_divisor_spread l (b i).2.2.2]
    · linarith [e i, m i, o R p, le_of_abs_le ((h.hasHeight z).abs_sub_tail_le l (ψ i))]
  refine ⟨C, fun c h R l => ⟨k h l, ?_⟩⟩
  simpa only [fieldMirror_G, ← omega_fmirror, fmirror_fmirror, h.proper.height_fmirror] using k h.isGeneric_fmirror l

end FormsAsCovers.Blur.Hodge
