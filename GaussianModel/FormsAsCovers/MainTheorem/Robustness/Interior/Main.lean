import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.DeepRounding
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.InteriorDecomposition
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.AlmostRegularComplex

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {B D h α α₀ : ∀ i, Deg (C i).H} {x ξ : ℝ}

theorem Within.abs₀ (w : Within 𝒰 C B (-x) x D) : Slight 𝒰 C fun i => |(D i).1 - (B i).1| - x • (C i).e.1 := by
  simpa using Within.abs (a := 0) (x := x) (B := B) (D := D) (𝒰 := 𝒰) (by simpa)

theorem Based.twist (b : Based 𝒰 C x 1 2 B h) (one : ξ ≤ 1) (dom : ∀ᶠ i in 𝒰, Dom (C i).A (ξ • h i) (α i) ∧ Dom (C i).A ((2⁻¹ : ℝ) • (C i).q) (α₀ i))
    (s : Slight 𝒰 C fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1) {n : ℕ} (l : (1 : ℝ) ≤ n) : Based 𝒰 C x 2⁻¹ (n * 2 + 1) (n • B + α₀) (n • h + α) := by
  refine ⟨((b.nsmul n).1.and dom).mono fun i ⟨m, _, e⟩ => (m.add (w' := -2⁻¹) (k' := 2⁻¹) ⟨?_, ?_⟩).mono, (b.2.and dom).mono fun i ⟨m, e, _⟩ => ?_, ((b.nsmul n).3.add s).le fun i y => ?_⟩
  · convert e.1 using 1; module
  · convert add_mem e.2 ((C i).A.nef.smul_mem (r := 2⁻¹) (by simp) (C i).q_le) using 1; module
  · simpa only [Nat.cast_smul_eq_nsmul] using! (e.of_le m (one.trans l)).1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.abs_apply, Submodule.coe_add, Pi.smul_apply, smul_eq_mul]
  grw [add_sub_add_comm, abs_add_le]; linarith [show x * (C i).e.1 y ≤ (x • (C i).e.1)⁺ y from le_posPart _]

theorem IsImage.rank_le {K N η a ε β R₀ Z} {σ : (∀ i, (C i).Mod) → ℝ} {am : ∀ i, IsAmple (C i).A (h i)} (im : IsImage 𝒰 C K η a x ε β R₀) {A R A' R' : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ}
    (r : Ranks.IsRank 𝒰 (L := fun i => (C i).stage ((Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))) i) (am i)) N σ) (f : ∀ i, (A i).IsFinite) (f' : ∀ i, (A' i).IsFinite)
    (b : Bounded N 𝒰 h fun i => (A' i).sp (R' i)) (p : ∀ n ∈ Finset.Icc 1 N, ∀ᶠ i in 𝒰, ∃ B, (C i).InNefDegreeRange 2⁻¹ (K - 1) B ∧
      (C i).Pair (4 * η) a (K * x) B ((A i).row (n • h i)) ((R i).row (n • h i)) ∧ (C i).Pair (4 * η) a (K * x) B ((A' i).row (n • h i)) ((R' i).row (n • h i))) :
    |σ (fun i => (A i).sp (R i)) - σ fun i => (A' i).sp (R' i)| ≤ 2 * (N * (N * (8 * ε))) := by
  have some i : ∃ (T : (C i).Mod) (u : (A i).sp (R i) ⟶ T) (v : (A' i).sp (R' i) ⟶ T), (C i).IsTight K (4 * η) a (K * x) ε → ∀ ⦃B D⦄, (C i).InNefDegreeRange 2⁻¹ (K - 1) B →
      (C i).Pair (4 * η) a (K * x) B ((A i).row D) ((R i).row D) → (C i).Pair (4 * η) a (K * x) B ((A' i).row D) ((R' i).row D) → isoError (u.app D) + isoError (v.app D) ≤ 8 * ε := by
    by_cases s : (C i).IsTight K (4 * η) a (K * x) ε
    exacts [let ⟨_, u, v, k⟩ := s.exists_maps (f i) (f' i) (R i) (R' i); ⟨_, u, v, fun _ => k⟩, ⟨_, 𝟙 _, 0, s.elim⟩]
  choose T u v near using some
  replace near := (im.tight.and ((Finset.eventually_all _).2 p)).mono fun i k n m => have p := (k.2 n m).choose_spec; near i k.1 p.1 p.2.1 p.2.2
  have l := near.mono fun _ k n m => le_of_add_le_of_nonneg_left (k n m) (isoError_nonneg _)
  have l' := near.mono fun _ k n m => le_of_add_le_of_nonneg_right (k n m) (isoError_nonneg _)
  have one := abs_le.1 (rank_map r u l ((bounded_iff u l).2 ((bounded_iff v l').1 b)))
  rw [abs_le]; constructor <;> linarith [abs_le.1 (rank_map r v l' b)]

theorem IsInner.rank_twist {K N : ℕ} {η a : ℝ} {Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))} {σ : (∀ i, (C i).Mod) → ℝ} {am : ∀ i, IsAmple (C i).A (h i)}
    (inner : IsInner K η a 𝒰 C) (x0 : 0 ≤ x) (narrow : 4 * (K * x) ≤ a) {A R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ}
    (r : Ranks.IsRank 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N σ) (fin : ∀ i, (A i).IsFinite) (b : Bounded N 𝒰 h fun i => ((C i).quot a).twist (α i))
    (based : ∀ n ∈ Finset.Icc 1 N, ∃ B, Based 𝒰 C x 2⁻¹ (K - 2) B (n • h + α))
    (rows : ∀ n ∈ Finset.Icc 1 N, ∃ S T, Within 𝒰 C (n • h + α) (-x) x S ∧ Within 𝒰 C (n • h + α) (a - x) (a + x) T ∧
      ∀ᶠ i in 𝒰, (A i).row (n • h i) = (C i).Γ.row (S i) ∧ (R i).row (n • h i) = (C i).Rel.row (T i)) :
    |σ (fun i => (A i).sp (R i)) - σ fun i => ((C i).quot a).twist (α i)| ≤ N * (N * (12 + 16 * (17 + 5 * lipschitzCostConstant d K))) * η := by
  have im := inner.isImage (R := fun i => shift (C i).Rel (a • (C i).e)) x0 narrow fun _ _ => rfl
  have := inner.le; have := inner.small
  have some i : ∃ f : (shift (C i).Γ (α i)).sp (shift (shift (C i).Rel (a • (C i).e)) (α i)) ⟶ ((C i).quot a).twist (α i),
      ∀ D, isoError (f.app D) = isoError (((C i).toQuot a).app (D + α i)) := by
    obtain ⟨e⟩ := nonempty_shift (C i).finite (shift (C i).Rel (a • (C i).e)) (α i)
    exact ⟨e.hom ≫ (GrMod.twistF _ _ (α i)).map ((C i).toQuot a), fun D => isoError_iso_comp ((GrMod.eval _ _ D).mapIso e).hom (((C i).toQuot a).app (D + α i))⟩
  choose f e using some
  have last : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError ((f i).app (n • h i)) ≤ 12 * η :=
    (Finset.eventually_all _).2 fun n m => (inner.toQuot_le x0 narrow (based n m).choose_spec.mono).mono fun i => (e i (n • h i)).trans_le
  have c := (bounded_iff f last).2 b
  have two := rank_map r f last c
  have three := im.rank_le (R := R) (A' := fun i => shift (C i).Γ (α i)) r fin (fun i _ => (C i).finite _) c fun n m => by
    obtain ⟨S, T, u, v, rows⟩ := rows n m
    obtain ⟨B, b⟩ := based n m
    filter_upwards [rows, im.pair b.mono, im.pair₂ (b.move u.1 u.abs₀).mono ((b.edge inner.nonneg).move v.1 v.abs).mono] with i rows p q
    rw [rows.1, rows.2]
    exact ⟨_, p.1, q, p.2.2⟩
  rw [abs_le] at two three ⊢
  constructor <;> linarith only [two, three]

variable (X) [NeZero d]

end FormsAsCovers.Summit.Robustness.Inner
