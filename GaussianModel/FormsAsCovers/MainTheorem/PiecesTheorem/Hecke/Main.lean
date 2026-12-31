import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.Decomposition
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.DominatingDivisor
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp Sheaves Filter Topology Fibres NumberField
open FormsAsCovers.Tests.Hecke (Good)
open Grand (Chain Exponent HasField Fld frank)
open Grand.Limit (Divisors units majorant_pos)
open FormsAsCovers.Graph (Pair IsGauss step)
open FormsAsCovers.Infinity.True (IsFamily)
open Period.Local (euler)
open scoped Matrix.Norms.Operator
variable {P ι : Type} {Z U υ F : P → ℝ} {L : List (P → ℝ)} {a : ℝ}

theorem isTest_congr {T : Sheaves P} {Q} {t s : T.Ob → ℝ} (h : T.IsTest Q a t) (e : ∀ M, Q M → s M = t M) : T.IsTest Q a s :=
  ⟨fun _ _ _ x a b c => by rw [e _ a, e _ b, e _ c]; exact h.1 x a b c, h.2, fun m => e _ m ▸ h.le m⟩

def after (Θ : Operator P) : Operator P →ₗ[ℝ] Operator P := ⟨⟨fun Φ T χ => Φ T (Θ T χ), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem isTest_zero {T : Sheaves P} {Q} (p : 0 ≤ a) : T.IsTest Q a 0 := ⟨fun _ => by simp, p, fun _ => by simpa using mul_nonneg p (T.mass_nonneg _)⟩

variable [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {B : (convex P).Convex} {Φ Θ : Operator P}

theorem Fills.const_mul [HasField n] {c : P → Chain n} {S} (h : Fills c S U) (p : 0 < a) : Fills c S (a * U ·) := by
  classical
  obtain ⟨M, h⟩ := h
  have smul (q) (φ : Exponent n) : (c q).val (a • φ) = a * (c q).val φ := by simp
  refine ⟨a * M, fun ε e => ?_⟩
  obtain ⟨s, x, y⟩ := h _ (div_pos e p)
  refine ⟨s.image (a • ·), Finset.forall_mem_image.2 fun φ m => ?_, fun q m => ?_⟩
  · simp only [smul]; exact ⟨(x φ m).1.const_mul p.le, fun q o => mul_le_mul_of_nonneg_left ((x φ m).2 q o) p.le⟩
  obtain ⟨φ, m, l⟩ := y q m
  exact ⟨_, Finset.mem_image_of_mem _ m, by beta_reduce; grw [l, smul]; exact le_of_eq (by field)⟩

variable (X) in
def IsProduct (Z : P → ℝ) (Θ : Operator P) : Prop := ∃ (ι : Type) (_ : Countable ι) (Ψ : ι → Operator P), (∀ i, IsClass d Z (Ψ i) ∧ IsLocal Z d (Ψ i)) ∧
  ∀ᶠ H in polars P, (∃ a, ∀ Y : X.Over, (theory H Y).IsTest ((theory H Y).LiesOn Z) a (Θ _ euler)) ∧
    ∀ ε > 0, ∃ i, ∀ Y : X.Over, (theory H Y).IsTest ((theory H Y).LiesOn Z) ε (Θ _ euler - Ψ i _ euler)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr : P → Pair n} {G : Good n N} {f : Lattices n N → ℝ} {σ : ℝ}

variable (h : IsFamily pr) (rank : 2 ≤ frank n)
include h rank

local notation "𝐒" => special pr G.v

variable (X G) in
theorem near_test (w : IsShort f σ) (j : ℕ) : ∀ᶠ H in polars P, ∀ a, (∃ b, ∀ (Y : X.Over) ⦃χ⦄, letI T := theory H Y
      T.IsTest (T.LiesOn 𝐒) a χ → T.IsTest (T.LiesOn 𝐒) b (test pr T (hecke G.v j f) 𝐒 χ)) ∧
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ (Y : X.Over) ⦃χ χ'⦄, letI T := theory H Y
      T.IsTest (T.LiesOn 𝐒) a χ → T.IsTest (T.LiesOn 𝐒) (1 / (m + 1)) (χ - χ') →
        T.IsTest (T.LiesOn 𝐒) ε (test pr T (hecke G.v j f) 𝐒 χ - test pr T (hecke G.v j (trim f (1 / (m + 1)))) 𝐒 χ') := by
  have s := isSpecial h rank G.not_mem
  classical
  have pos (m : ℕ) : 0 < 1 / (m + 1 : ℝ) := by positivity
  have u : IsShort (hecke G.v j f) _ := ⟨w.1.hecke j G.not_mem, Good.spot_hecke G.not_mem w.2⟩
  have v (m) : IsShort _ _ := ⟨(isSmall_trim G w (pos m) j).1, (isSmall_trim G w (pos m) j).2⟩
  have rest (m : ℕ) : IsShort (hecke G.v j (f - trim f (1 / (m + 1 : ℝ)))) _ := ⟨IsWeight.hecke j G.not_mem ⟨fun g => (w.1.lipschitz g).comp
    (LocallyLipschitz.id.sub (LocallyLipschitz.id.sub ((LocallyLipschitz.id.const_min _).const_max _))), fun d => ⟨_, (w.1.bound (d * 2)).choose_spec.sub_trim (pos m)⟩⟩,
      Good.spot_hecke G.not_mem fun o => w.2 fun z => o (by simp [trim, z, (pos m).le, -one_div])⟩
  obtain ⟨H₀, cv, norm⟩ := Fibres.exists_norm N h rank
  obtain ⟨e, q, E, norm⟩ := norm d
  obtain ⟨⟨A, bound⟩, ⟨D, l⟩, C, b⟩ := And.intro (u.1.bound e) (And.intro (exists_bound_hecke j e G.not_mem) (w.1.bound (e * 2)))
  filter_upwards [polars_mem (Space.mem_div cv),
    polars_true X (norm (ρ := id) (fun _ => id) s u bound), polars_true X (s.isLocal u).linear, eventually_countable_forall.2 fun m => polars_true X
      ((s.linear u (v m) 1 (-1)).and (norm (ρ := id) (fun _ => id) s (rest m) (l _ _ (b.sub_trim (pos m)))))] with H mH one lin two a
  obtain ⟨R, R1, dom⟩ := ((eventually_ge_atTop 1).and ((Transport.IsAmple.polar (A := X.self.all.rich H)).eventually ⟨H₀, mH⟩)).exists
  have nef (Y : X.Over) : R • (theory H Y).H - H₀ ∘ id ∈ (theory H Y).Nef := ⟨_, dom.2, rfl⟩
  refine ⟨⟨_, fun Y _ t => one Y R R1 (nef Y) t⟩, fun ε p => ?_⟩
  have lim : Continuous fun x : ℝ => E * R ^ q * A * x + E * R ^ q * (D * √(C * x)) * (a + |(-1 : ℝ)| * x) := by fun_prop
  filter_upwards [((lim.tendsto' 0 0 (by simp)).comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually_le_const p] with m le Y χ χ' t t'
  have k := isTest_congr (s := χ') (t.add (t'.smul (-1))) (by simp)
  refine isTest_congr (((one Y R R1 (nef Y) t').add ((two m Y).2 R R1 (nef Y) k)).of_le le) fun M on => ?_
  have x := lin Y t k 1 (-1) M on; have y := (two m Y).1 k M on
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, ← hecke_sub G.not_mem] at x y
  exact .trans (by dsimp only [Pi.sub_apply]; ring) (congrArg₂ (· + ·) x y).symm

theorem IsProduct.test (k : IsProduct X 𝐒 Θ) (w : IsShort f σ) : IsProduct X 𝐒 fun T χ => test pr T f 𝐒 (Θ T χ) := by
  obtain ⟨ι, _, Ψ, good, near⟩ := k
  have sm (m : ℕ) := isSmall_trim (ε := 1 / (m + 1)) G w (by positivity) 0
  have s := isSpecial h rank G.not_mem
  refine ⟨ℕ × ι, inferInstance, _, fun x => ⟨(isClass_test G h rank (sm x.1)).comp (good x.2).1 (good x.2).2,
    (s.isLocal ⟨(sm x.1).1, (sm x.1).2⟩).comp (good x.2).2 s.1.div⟩, ?_⟩
  filter_upwards [near, near_test X G h rank w 0] with H ⟨⟨a, t⟩, near⟩ k
  rw [hecke_zero G.not_mem w.1] at k
  refine ⟨(k a).1.imp fun _ k Y => k Y (t Y), fun ε p => ?_⟩
  obtain ⟨m, k⟩ := ((k a).2 ε p).exists
  obtain ⟨i, near⟩ := near (1 / (m + 1)) (by positivity)
  exact ⟨(m, i), fun Y => k Y (t Y) (near Y)⟩

end FormsAsCovers.Summit.Hecke
