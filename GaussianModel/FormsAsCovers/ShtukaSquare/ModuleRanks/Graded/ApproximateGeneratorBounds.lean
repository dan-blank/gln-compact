import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ApproximateGeneratorsCertificate
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LargeSubrings
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.BoundaryRemoval
import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations.Laurent QuaternionForms Submodule Filter
open scoped ENNReal NNReal
variable {R Ω Λ κ J : Type} [Sections R] [Fintype Ω] [Ring Λ] {Y : Space R} {A B C : Ω → Set (ℚ × R)} {𝔞 : Set (ℚ × R)} {w : ℚ} {𝓣 : Finset ℚ} {r ε : ℝ≥0∞} {f : R}

theorem eventually_rspan (sub : 𝔞 ⊆ (sections R).all) (m : f ∈ rspan 𝔞 w) : ∀ᶠ 𝓡 in (sections R).large, f ∈ 𝓡.sec w ∧
    ∀ ⦃N : SubquotientModule₂ ℚ R Λ⦄ ⦃Z⦄, N.Over 𝓡 → N.Stable 𝓡 Z → ∀ T, ∀ ξ ∈ Z (T - w), N.act (T - w) T f ξ ∈ N.ideal 𝔞 Z T := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨p, m, s, k, rfl⟩ := m
    filter_upwards [Graded.eventually_mem (sub m), Graded.eventually_mem (𝓐 := sections R) (a := w - p.1) (s := s) (by simpa [sections] using k)] with 𝓡 a b
    refine ⟨by simpa using 𝓡.mul_mem a b, fun N Z h z T ξ x => ?_⟩
    rw [← sub_sub_sub_cancel_left _ _ T] at b
    exact h.act_act (Graded.mem_sub a T) b ξ ▸ SubquotientModule₂.mem_ideal m rfl (z b ξ x)
  | zero => exact .of_forall fun _ => ⟨zero_mem _, fun N Z h _ _ _ _ => by simp [h.zero]⟩
  | add _ _ _ _ a b =>
    filter_upwards [a, b] with 𝓡 a b
    exact ⟨add_mem a.1 b.1, fun N Z h z T ξ x => by rw [h.add (by simpa using a.1) (by simpa using b.1)]; exact add_mem (a.2 h z T ξ x) (b.2 h z T ξ x)⟩
  | neg _ _ a =>
    filter_upwards [a] with 𝓡 a
    exact ⟨neg_mem a.1, fun N Z h z T ξ x => by rw [← zero_sub, h.map_sub (zero_mem _) (by simpa using a.1)]; simpa [h.zero] using a.2 h z T ξ x⟩

theorem span_singles [DecidableEq Ω] {N : SubquotientModule₂ ℚ R Λ} {𝓡} (h : N.Over 𝓡) (A : Ω → Set (ℚ × R)) (T) :
    N.span (⋃ ω, moved (Pi.single ω) (A ω)) T = .pi .univ fun ω => N.ideal (A ω) N.top T := by
  simp only [SubquotientModule₂.span, SubquotientModule₂.ideal, iSup_iUnion, iSup_image, ← iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
  refine iSup_congr fun ω => biSup_congr fun p _ => ?_
  congr 1; ext ξ i; by_cases e : i = ω <;> simp [e, h.zero]

theorem spanOf_singles [DecidableEq Ω] (A : Ω → Set (ℚ × R)) (T) : spanOf (fun t : ℚ => Y.Γ t) (⋃ ω, moved (Pi.single ω) (A ω)) T = directSumIdeal Y A T := by
  simp only [spanOf, directSumIdeal, idealInDegree, Space.im, Space.times, iSup_iUnion, iSup_image, ← iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp, Rat.cast_sub]
  refine iSup_congr fun ω => biSup_congr fun p _ => ?_
  congr 1; ext ξ i; by_cases e : i = ω <;> simp [e]

theorem thick_ideal {N : SubquotientModule₂ ℚ R Λ} {𝓡 G m 𝔞 𝔟} (h : (N.mod N.top ⊥).Thick 𝓡 G Y {0} m) (a : 𝔞 ⊆ 𝓡.all) (b : 𝔟 ⊆ 𝓡.all) (T) :
    G (N.ideal 𝔞 N.top T) (N.ideal 𝔟 N.top T) ≤ m * Y.G (idealInDegree Y 𝔞 T) (idealInDegree Y 𝔟 T) := by
  have := h.le (Gen := ⋃ ω : Unit, moved (Pi.single ω) 𝔞) (Rel := ⋃ ω, moved (Pi.single ω) 𝔟) T (by
    rintro _ (⟨_, ⟨_, rfl⟩, p, m, rfl⟩ | ⟨_, ⟨_, rfl⟩, p, m, rfl⟩) _; exacts [a m, b m])
  rw [span_singles h.1, span_singles h.1, Finset.sum_singleton, spanOf_singles, spanOf_singles] at this
  simpa [directSumIdeal] using! this

variable (Y A B C w 𝓣 ε) in
structure Serves (Λ : Type) [Ring Λ] (𝓡 : Graded ℚ R) (u : κ → Ω → R) : Prop where
  mem (k ω) : u k ω ∈ 𝓡.sec w
  inside (k ω) ⦃N : SubquotientModule₂ ℚ R Λ⦄ ⦃Z : ℚ → Submodule Λ N.V⦄ : N.Over 𝓡 → N.Stable 𝓡 Z → ∀ T, ∀ ξ ∈ Z (T - w), N.act (T - w) T (u k ω) ξ ∈ N.ideal (C ω) Z T
  onto {N : SubquotientModule₂ ℚ R Λ} {G : Gauge Λ} {m : ℝ≥0} : (N.mod N.top ⊥).Thick 𝓡 G Y {0} m → ∀ T ∈ 𝓣, G (.pi .univ fun ω => N.ideal (A ω) N.top T)
    ((⨆ k, (N.top (T - w)).map (.pi fun ω => N.act (T - w) T (u k ω))) ⊔ .pi .univ fun ω => N.ideal (B ω) N.top T) ≤ m * ε

theorem eventually_serves [Finite κ] {u : κ → Ω → R} (sub : ∀ ω, A ω ∪ B ω ∪ C ω ⊆ (sections R).all) (count : ∀ ω, (A ω ∪ B ω ∪ C ω).Countable)
    (mem : ∀ k ω, u k ω ∈ rspan (C ω) w) (le : ∀ T ∈ 𝓣, Y.G (directSumIdeal Y A T) (cols Y u (T - w) ⊔ directSumIdeal Y B T) ≤ ε) : ∀ᶠ 𝓡 in (sections R).large, Serves Y A B C w 𝓣 ε Λ 𝓡 u := by
  classical
  filter_upwards [eventually_all.2 fun ω => Graded.eventually_subset (sub ω) (count ω),
    eventually_all.2 fun k => eventually_all.2 fun ω => eventually_rspan (Λ := Λ) (Set.subset_union_right.trans (sub ω)) (mem k ω)] with 𝓡 sub h
  refine ⟨(h · · |>.1), (h · · |>.2), fun {N G m} thick T mT => le_trans ?_ (mul_le_mul_right (le T mT) _)⟩
  have single {p} (m : p ∈ 𝓡.all) (ω i : Ω) : (Pi.single ω p.2 : Ω → R) i ∈ 𝓡.sec p.1 := by rw [Pi.single_apply]; split_ifs; exacts [m, zero_mem _]
  have := thick.le (Gen := ⋃ ω, moved (Pi.single ω) (A ω)) (Rel := .range (fun k => (w, u k)) ∪ ⋃ ω, moved (Pi.single ω) (B ω)) T (by
    rintro _ (⟨_, ⟨ω, rfl⟩, p, m, rfl⟩ | ⟨k, rfl⟩ | ⟨_, ⟨ω, rfl⟩, p, m, rfl⟩) i
    exacts [single (sub ω (.inl (.inl m))) ω i, (h k i).1, single (sub ω (.inl (.inr m))) ω i])
  rw [← Rat.cast_sub]
  rwa [SubquotientModule₂.span.eq_1 _ (_ ∪ _), iSup_union, ← SubquotientModule₂.span.eq_1 _ (⋃ _, _), span_singles thick.1, span_singles thick.1, Finset.sum_singleton, sub_zero, spanOf.eq_1 _ (_ ∪ _), iSup_union,
    ← spanOf.eq_1 (fun t : ℚ => Y.Γ t) (⋃ _, _), spanOf_singles, spanOf_singles, iSup_range, iSup_range, show Submodule.pi .univ (fun _ : Ω => (N.mod N.top ⊥).bot T) = ⊥ from pi_univ_bot,
    sup_bot_eq] at this

theorem Cert.eventually_le (h : Cert Y A B C {w} 𝓣 r ε) (sub : ∀ ω, A ω ∪ B ω ∪ C ω ⊆ (sections R).all) (count : ∀ ω, (A ω ∪ B ω ∪ C ω).Countable) :
    ∀ᶠ 𝓡 in (sections R).large, ∀ ⦃N : SubquotientModule₂ ℚ R Λ⦄ ⦃G m⦄, N.Over 𝓡 → (N.mod N.top ⊥).Thick 𝓡 G Y {0} m → ∀ T ∈ 𝓣,
      ∑ ω, G (N.ideal (A ω) N.top T) (N.ideal (B ω) N.top T ⊔ N.ideal (C ω) N.bot T) ≤ m * ε + r * N.len G (T - w) := by
  obtain ⟨w, rfl, κ, _, u, card, mem, le⟩ := h
  filter_upwards [eventually_serves (Λ := Λ) sub count mem le] with 𝓡 h N G m laws thick T mT
  rw [← G.pi]
  refine (G.triangle ..).trans (add_le_add (h.onto thick T mT) ((G.sup_le_add ..).trans ((add_le_of_nonpos_right (G.eq_zero (Submodule.pi_mono fun _ _ => le_sup_left)).le).trans ?_)))
  refine (G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (N.len G (T - w)) fun k _ => ?_).trans (by simpa using mul_le_mul_left card _))
  refine le_trans (G.mono ?_ (map_le_iff_le_comap.2 fun ξ m ω _ => mem_sup_right (h.inside k ω laws laws.bot T ξ m))) (G.map_le (.pi fun ω => N.act (T - w) T (u k ω)) ..)
  exact map_le_iff_le_comap.2 fun ξ m => ⟨_, ⟨ξ, m, rfl⟩, funext fun ω => laws.act_one (by simpa using h.mem k ω) ξ⟩

theorem exists_swap_const {ι : Type} [Countable ι] (g : 𝔖) (s : ι → R) : ∃ θ : (consts R)ˣ, ∀ i, θ.1.1 * s i = g • s i * θ.1.1 := by
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range s)
  obtain ⟨θ, m, u, -, e⟩ := CField.swaps_const g ∅ x Set.countable_empty (by simp)
  obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ m) |>.1 u).exists_right_inv
  have inv : θ * θ' = 1 := congrArg Const.val inv
  exact ⟨⟨⟨θ, m⟩, ⟨θ', θ'.mem⟩, Subtype.ext inv, Subtype.ext (mul_eq_one_symm inv)⟩, fun k => let ⟨n, h⟩ := sub ⟨k, rfl⟩; h ▸ e n⟩

variable {𝓡 : Graded ℚ R} {G : Gauge Λ} {ρ : SubquotientModule₂ ℚ R Λ → ℝ≥0∞} {K : ℝ≥0} {Z : Set ℚ} {P : SubquotientModule₂ ℚ R Λ}

variable (Y 𝓡 G Z) in
def IsLow (N : SubquotientModule₂ ℚ R Λ) : Prop := ∃ 𝒢 m, (∀ g ∈ 𝒢, g ∈ Z) ∧ N.Thick 𝓡 G Y 𝒢 m

variable (rank : IsRank 𝓡 ρ) (bound : ∀ N, IsLow Y 𝓡 G Z N → ρ N ≤ K * N.mass G 𝓣) (laws : P.Over 𝓡)
include rank laws

include bound

end FormsAsCovers.Blur.ModuleRanks.Layer
