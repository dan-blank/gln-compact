import Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

section hecke
variable {G : Type} [Group G]
def dc (U : Subgroup G) (g : G) : Set (G ⧸ U) := {c | ∃ u ∈ U, c = ((u * g : G) : G ⧸ U)}
def av {X : Type} [AddCommMonoid X] [Module ℂ X] (U : Subgroup G) (g : G) (F : G → X) : X :=
  ((dc U g).ncard : ℂ)⁻¹ • ∑ᶠ c ∈ dc U g, F c.out
def hk (U : Subgroup G) (g : G) (f : G → ℂ) (y : G) : ℂ := av U g fun x => f (x⁻¹ * y)
structure Seq (G : Type) where
  g : ℕ → G
  ξ : ℕ → ℂ
def Seq.A (s : Seq G) (U : Subgroup G) (m : ℕ) (f : G → ℂ) (y : G) : ℂ :=
  f y - ∑ i ∈ Finset.range m, ((2 : ℂ) ^ (i + 1) * (1 + ‖s.ξ i‖) ^ 2)⁻¹ *
    (hk U (s.g i)⁻¹ (fun x => hk U (s.g i) f x - s.ξ i * f x) y -
      conj (s.ξ i) * (hk U (s.g i) f y - s.ξ i * f y))
def Seq.Van (s : Seq G) (U : Subgroup G) (T : (G → ℂ) → ℂ) (f : G → ℂ) : Prop :=
  ∃ t : ℕ → ℂ, (∀ m, Tendsto (fun r => T ((s.A U m)^[r] f)) atTop (𝓝 (t m))) ∧ Tendsto t atTop (𝓝 0)
def Seq.Eig {X : Type} [AddCommMonoid X] [Module ℂ X] (s : Seq G) (U : Subgroup G) (F : G → X) : Prop :=
  ∀ i x, av U (s.g i) (fun y => F (x * y)) = s.ξ i • F x
end hecke

section ana
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
def Bd (Γ : Subgroup H) (φ : H → ℂ) : Prop := ∀ Q : Set H, IsCompact Q → ∃ M : ℝ, ∀ x ∈ Q, ∀ y ∈ Q,
  Summable (fun δ : Γ => ‖φ (x * δ * y)‖) ∧ ∑' δ : Γ, ‖φ (x * δ * y)‖ ≤ M
def Fac (Γ : Subgroup H) (μ : Measure H) (φ : H → ℂ) : Prop := Continuous φ ∧ Bd Γ φ ∧
  ∃ (r : ℕ) (a κ : Fin r → H → ℂ), (∀ j, Continuous (a j) ∧ Bd Γ (a j) ∧ Measurable (κ j) ∧
    (∃ M : ℝ, ∀ x, ‖κ j x‖ ≤ M) ∧ ∃ Q, IsCompact Q ∧ ∀ x ∉ Q, κ j x = 0) ∧
    ∀ g, φ g = ∑ j, ∫ y, κ j y * a j (g * y) ∂μ
end ana

structure Bump (n : ℕ) where
  Ψ : (Fin n → Fin n → ℂ) → ℝ
  sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ
  cs : HasCompactSupport Ψ
  nn : ∀ a, 0 ≤ Ψ a
  pos : ∀ a ∈ tsupport Ψ, ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ Matrix.of a *ᵥ v).re
  one : Ψ (fun i j => (1 : Matrix (Fin n) (Fin n) ℂ) i j) ≠ 0
def Bump.φ {n : ℕ} (b : Bump n) (N : ℕ) (x : GL (Fin n) ℂ) : ℂ :=
  b.Ψ (fun i j => (x.val + x.valᴴ) i j) * (conj x.val.det)⁻¹ ^ N

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

variable (E) in
structure Lev where
  M : Pl E → ℕ
  pos : ∀ w, 0 < M w
  cj : ∀ w, M (conjPlace E w) = M w
  fin : {w | M w ≠ 1}.Finite
variable (E) in
structure Half where
  W : Set (Pl E)
  spec : ∀ w, conjPlace E w ≠ w ↔ w ∈ W ∨ conjPlace E w ∈ W
  disj : ∀ w ∈ W, conjPlace E w ∉ W
def Lev.erase (L : Lev E) (w : Pl E) (hw : conjPlace E w = w) : Lev E where
  M := Function.update L.M w 1
  pos u := by by_cases h : u = w <;> simp [h, L.pos]
  cj u := by
    by_cases h : u = w
    · simp [h, hw]
    · rw [Function.update_of_ne h, Function.update_of_ne fun e => h (by rw [← cPl_cPl u, e, hw]), L.cj]
  fin := L.fin.subset fun u h => by by_cases e : u = w <;> simp_all

variable (Z : Setup n B C S) (L : Lev E)
def LocalCongruenceUnits (w : Pl E) : Subgroup (LocalAlgebraAt B w)ˣ where
  carrier := {x | x.val ∈ Z.F.O w ∧ (x⁻¹).val ∈ Z.F.O w ∧ ∃ y ∈ Z.F.O w, x.val - 1 = L.M w • y}
  one_mem' := ⟨one_mem _, one_mem _, 0, zero_mem _, by simp⟩
  mul_mem' := by
    rintro x x' ⟨a, b, y, c, d⟩ ⟨a', b', y', c', d'⟩
    refine ⟨mul_mem a a', by rw [mul_inv_rev]; exact mul_mem b' b, x * y' + y, add_mem (mul_mem a c') c, ?_⟩
    rw [smul_add, ← mul_smul_comm, ← d, ← d', Units.val_mul]; noncomm_ring
  inv_mem' := by
    rintro x ⟨a, b, y, c, d⟩
    refine ⟨b, a, -((x⁻¹).val * y), neg_mem (mul_mem b c), ?_⟩
    rw [smul_neg, ← mul_smul_comm, ← d, mul_sub, Units.inv_mul]; noncomm_ring
def FiniteAdelicCongruenceUnits : Subgroup (FiniteAdelicUnits E B) := ⨅ w, (LocalCongruenceUnits Z L w).comap (prF w)
def UL : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := ⨅ w, (LocalCongruenceUnits Z L w).comap (prG C w)
def lift (C : AdConj E) (h : Half E) (y : FiniteAdelicUnits E B) : FiniteAdelicUnitaryGroup₄ B C := Classical.epsilon fun g =>
  (∀ w ∈ h.W, prG C w g = prF w y) ∧ ∀ w, conjPlace E w = w → prG C w g = 1
variable (A : Arch n (E := E) B)
def dgF (C : AdConj E) (x : FiniteAdelicUnits E B) : FiniteAdelicUnits E B :=
  ⟨dag B (adc C) x.val, dag B (adc C) (x⁻¹).val, by rw [← adjointInvolution_mul, Units.inv_mul, dagger_one],
    by rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]⟩
def dgI (x : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨x.valᴴ, (x⁻¹).valᴴ, by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one],
    by rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]⟩
variable {A} in
def dgH (C : AdConj E) (x : AdelicAlgebraUnits A) : AdelicAlgebraUnits A := (fun i => dgI (x.1 i), dgF C x.2)
structure Dom where
  μ : Measure (AdelicAlgebraUnits A)
  D : Set (AdelicAlgebraUnits A)
  haar : μ.IsHaarMeasure
  ms : MeasurableSet D
  fd : IsFundamentalDomain (Gam A) D μ
  cpt : ∃ Q, IsCompact Q ∧ D ⊆ Q
def IsCl (X : Finset (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  ∀ g, ∃! a, a ∈ X ∧ ∃ γ : unitary B, ∃ u ∈ UL Z L, g = jG B C γ * a * u
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
def IsAdmissibleType (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ' κ' ℂ) : Prop :=
  (∀ g, (∀ w ∈ S, prG C w g = 1) → τ g = 1) ∧ ∀ u ∈ UL Z L, τ u = 1
def IsAdmissibleHeckeSequence (h : Half E) (w : ℕ → Pl E) (s : Seq (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  ∀ i, w i ∈ h.W ∧ w i ∉ S ∧ L.M (w i) = 1 ∧ s.g i ∈ LocalUnitarySubgroup₂ B C (w i)
def up (C : AdConj E) (w : Pl E) (g : FiniteAdelicUnitaryGroup₄ B C) : FiniteAdelicUnits E B := Classical.epsilon fun y =>
  prF w y = prG C w g ∧ ∀ u, u ≠ w → prF u y = 1
end
end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

structure Soft : Prop where
  tgF : IsTopologicalGroup (FiniteAdelicUnits E B)
  t2F : T2Space (FiniteAdelicUnits E B)
  tg : IsTopologicalGroup (AdelicAlgebraUnits A)
  lc : LocallyCompactSpace (AdelicAlgebraUnits A)
  t2 : T2Space (AdelicAlgebraUnits A)
  sc : SecondCountableTopology (AdelicAlgebraUnits A)
  cnt : Countable (Gam A)
  disc : ∀ Q : Set (AdelicAlgebraUnits A), IsCompact Q → (Q ∩ Gam A).Finite
  J_open : ∀ L, IsOpen (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B))
  J_cpt : ∀ L, IsCompact (FiniteAdelicCongruenceUnits Z L : Set (FiniteAdelicUnits E B))
  U_open : ∀ L, IsOpen (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C))
  U_cpt : ∀ L, IsCompact (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C))
  U_basis : ∀ V ∈ 𝓝 (1 : FiniteAdelicUnitaryGroup₄ B C), ∃ L, (UL Z L : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ V
  continuousLocalProjection : ∀ w, Continuous (prF (E := E) (B := B) w)
  extF : ∀ x y : FiniteAdelicUnits E B, (∀ w, prF w x = prF w y) → x = y
  ae : ∀ L (x : FiniteAdelicUnits E B), {w | prF w x ∉ LocalCongruenceUnits Z L w}.Finite
  glue : ∀ L (y : ∀ w, (LocalAlgebraAt B w)ˣ), {w | y w ∉ LocalCongruenceUnits Z L w}.Finite → ∃ x : FiniteAdelicUnits E B, ∀ w, prF w x = y w
  inc : ∀ w, ∃ j : (LocalAlgebraAt B w)ˣ →* FiniteAdelicUnits E B, Continuous j ∧ (∀ x, prF w (j x) = x) ∧ ∀ x u, u ≠ w → prF u (j x) = 1
  continuousInvolution : Continuous (dgH (A := A) C)
  involutionInvolution : ∀ x : AdelicAlgebraUnits A, dgH C (dgH C x) = x
  dg_mul : ∀ x y : AdelicAlgebraUnits A, dgH C (x * y) = dgH C y * dgH C x
  involutionRational : ∀ b : Bˣ, dgH C (rationalToAdelicUnits A b) = rationalToAdelicUnits A (star b)
  involutionTwo : dgH C (two A) = two A
  involutionMemCongruenceUnits : ∀ L w (x : FiniteAdelicUnits E B), prF w x ∈ LocalCongruenceUnits Z L w → prF (conjPlace E w) (dgF C x) ∈ LocalCongruenceUnits Z L (conjPlace E w)
  involutionLocal : ∀ w (x y : FiniteAdelicUnits E B), prF w x = prF w y → prF (conjPlace E w) (dgF C x) = prF (conjPlace E w) (dgF C y)
  lift : ∀ (h : Half E) (y : FiniteAdelicUnits E B), (∀ w ∈ h.W, prG C w (lift C h y) = prF w y) ∧
    ∀ w, conjPlace E w = w → prG C w (lift C h y) = 1
  extW : ∀ (h : Half E) (g g' : FiniteAdelicUnitaryGroup₄ B C), (∀ w, w ∈ h.W ∨ conjPlace E w = w → prG C w g = prG C w g') → g = g'
  up : ∀ w g, prF w (up (B := B) C w g) = prG C w g ∧ ∀ u, u ≠ w → prF u (up C w g) = 1
  cl : ∀ L, ∃ X, IsCl Z L X
  stab : ∀ L (a : FiniteAdelicUnitaryGroup₄ B C), Finite {γ : unitary B // a⁻¹ * jG B C γ * a ∈ UL Z L}
def HermitianCongruenceUnitsAreNorms : Prop := ∀ L, ∀ h ∈ FiniteAdelicCongruenceUnits Z L, dgF C h = h → ∃ j ∈ FiniteAdelicCongruenceUnits Z L, h = dgF C j * j
variable (C) in
def Rec : Prop := ∀ a : E, star a = a → (∃ y : (Ad E)ˣ, algebraMap E (Ad E) a = C.c y * y) →
  ∀ v : InfinitePlace E, ¬ ∀ φ : E →+* ℂ, 0 < (φ a).re * if InfinitePlace.mk φ = v then -1 else 1

variable (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E) (d : Dom A)
variable {A} in
def Dom.all (d : Dom A) : Set (AdelicAlgebraUnits A) := ⋃ k : ℤ, (fun x => two A ^ k * x) '' d.D
end

end UnitaryTraceComparison
end
end
section

open scoped Matrix ComplexConjugate ComplexOrder Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} (b : Bump n) (N : ℕ)
abbrev G (n : ℕ) := GL (Fin n) ℂ
theorem psi_zero (hn : 0 < n) : b.Ψ (fun _ _ => 0) = 0 := by
  by_contra h
  have := b.pos _ (subset_tsupport _ h) (fun _ => 1) fun e => one_ne_zero (congrFun e ⟨0, hn⟩)
  simp [Matrix.mulVec, dotProduct] at this

variable {I : Type} [Fintype I] [DecidableEq I]
def sg (i₀ : I) (η : ℂ) (i : I) : ℂ := if i = i₀ then η else 1
end UnitaryTraceComparison.G1
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Spec
variable {G G' : Type} [Group G] [Group G'] {X Y : Type} [AddCommMonoid X] [Module ℂ X]
  [AddCommMonoid Y] [Module ℂ Y] {U : Subgroup G} {g : G}

theorem out_mk (U : Subgroup G) (x : G) : ∃ u ∈ U, (x : G ⧸ U).out = x * u := by
  obtain ⟨u, h⟩ := QuotientGroup.mk_out_eq_mul U x
  exact ⟨u, u.2, h⟩
theorem doubleCoset_nonempty : (dc U g).Nonempty := ⟨_, 1, one_mem _, rfl⟩
theorem fin_q [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G)) {Q : Set G}
    (hc : IsCompact Q) : ((fun x : G => (x : G ⧸ U)) '' Q).Finite := by
  have := QuotientGroup.discreteTopology ho
  exact (hc.image QuotientGroup.continuous_mk).finite_of_discrete
theorem doubleCoset_finite_of_isOpen_of_isCompact [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G))
    (hc : IsCompact (U : Set G)) (g : G) : (dc U g).Finite := by
  refine (fin_q ho (hc.image (continuous_mul_const g))).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
theorem doubleCosetAverage_eq_smul_sum (hf : (dc U g).Finite) (F : G → X) :
    av U g F = ((dc U g).ncard : ℂ)⁻¹ • ∑ c ∈ hf.toFinset, F c.out := by
  unfold av; rw [finsum_mem_eq_finite_toFinset_sum _ hf]
theorem map_doubleCosetAverage (hf : (dc U g).Finite) (l : X →ₗ[ℂ] Y) (F : G → X) :
    l (av U g F) = av U g fun x => l (F x) := by
  simp only [doubleCosetAverage_eq_smul_sum hf, map_smul, map_sum]
theorem doubleCosetAverage_const (hf : (dc U g).Finite) (a : X) : av U g (fun _ => a) = a := by
  have : ((dc U g).ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((Set.ncard_pos hf).2 doubleCoset_nonempty).ne'
  rw [doubleCosetAverage_eq_smul_sum hf, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hf, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ this, one_smul]
theorem exists_ne_zero_of_doubleCosetAverage_ne_zero {F : G → X} (h : av U g F ≠ 0) : ∃ c ∈ dc U g, F c.out ≠ 0 := by
  by_contra! e
  exact h (by unfold av; rw [finsum_mem_of_eqOn_zero e, smul_zero])
theorem doubleCosetAverage_mul_left {F : G → X} (hF : ∀ u ∈ U, ∀ x, F (x * u) = F x) {k} (hk : k ∈ U) :
    av U g (fun x => F (k * x)) = av U g F := by
  unfold av; congr 1
  refine finsum_mem_eq_of_bijOn (fun c => k • c) ⟨?_, fun _ _ _ _ e => smul_left_cancel k e, ?_⟩ fun c _ => ?_
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨k * u, mul_mem hk hu, by simp [mul_assoc]⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨k⁻¹ * u, mul_mem (inv_mem hk) hu, rfl⟩, by simp [mul_assoc]⟩
  · obtain ⟨u, hu, e⟩ := out_mk U (k * c.out)
    have : k • c = ((k * c.out : G) : G ⧸ U) := by
      conv_lhs => rw [← c.out_eq]
      rfl
    simp only [this, e, hF u hu]
theorem doubleCosetAverage_map_eq_comp {J : Subgroup G'} (l : G' →* G) (y : G') (hl : ∀ j ∈ J, l j ∈ U)
    (hs : ∀ u ∈ U, ∃ j ∈ J, (l (j * y))⁻¹ * (u * l y) ∈ U)
    (hi : ∀ j ∈ J, l (y⁻¹ * j * y) ∈ U → y⁻¹ * j * y ∈ J) {F : G → X} (hF : ∀ u ∈ U, ∀ x, F (x * u) = F x) :
    av U (l y) F = av J y fun x => F (l x) := by
  let m : G' ⧸ J → G ⧸ U := fun c => l c.out
  have hm : ∀ x : G', m x = l x := fun x => by
    obtain ⟨u, hu, e⟩ := out_mk J x
    simp only [m, e, map_mul]
    exact QuotientGroup.mk_mul_of_mem _ (hl u hu)
  have bij : Set.BijOn m (dc J y) (dc U (l y)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨l u, hl u hu, by rw [hm, map_mul]⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ e
      rw [hm, hm, QuotientGroup.eq, ← map_inv, ← map_mul] at e
      have t : (u * y)⁻¹ * (u' * y) = y⁻¹ * (u⁻¹ * u') * y := by group
      rw [QuotientGroup.eq, t]
      exact hi _ (mul_mem (inv_mem hu) hu') (t ▸ e)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j, hj, e⟩ := hs u hu
      exact ⟨_, ⟨j, hj, rfl⟩, by rw [hm, QuotientGroup.eq]; exact e⟩
  unfold av
  rw [← bij.image_eq, Set.InjOn.ncard_image bij.injOn, bij.image_eq]
  congr 1
  refine (finsum_mem_eq_of_bijOn m bij fun c _ => ?_).symm
  obtain ⟨u, hu, e⟩ := out_mk U (l c.out)
  simp only [m, e, hF u hu]
end UnitaryTraceComparison.Spec
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison
namespace Spec
theorem A_eq {G : Type} [Group G] (s : Seq G) (U : Subgroup G) (m : ℕ) (f : G → ℂ) :
    s.A U m f = f - ∑ i ∈ Finset.range m, ((2 : ℂ) ^ (i + 1) * (1 + ‖s.ξ i‖) ^ 2)⁻¹ •
      (hk U (s.g i)⁻¹ (hk U (s.g i) f - s.ξ i • f) - conj (s.ξ i) • (hk U (s.g i) f - s.ξ i • f)) := by
  funext y
  simp only [Seq.A, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} {Z : Setup n B C S} {A : Arch n (E := E) B} {L : Lev E} {hf : Half E}

variable (sf : Soft Z A)
include sf
end Spec
end UnitaryTraceComparison
end
end
