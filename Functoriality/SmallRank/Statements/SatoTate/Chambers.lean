import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
section
variable {n : ℕ}
def Gap (C : ℤ) (β : W n) : Prop := ∀ i j, i ≠ j → C ≤ |β i - β j|
def IsSupportedWeightOfDegree (I : Finset (Fin n)) (d : ℤ) (β : W n) : Prop := (∀ i ∉ I, β i = 0) ∧ ∑ i, β i = d
def Orth (A : W n → W n → ℂ) : Prop := ∀ η > (0 : ℝ), ∀ a a' : W n, ∃ C, ∀ β, Gap C β →
  ‖A (β + a) (β + a') - (if a = a' then 1 else 0)‖ ≤ η
end
structure Cx (n : ℕ) (B : Type) where
  Y : Set (W n)
  r : W n → B
  P : B → B →₀ ℤ
  c : B → W n → ℂ
  A : W n → W n → ℂ
  h : IntLaurentPolynomialRing n
  Pp : ∀ a a', 0 ≤ P a a'
  e3 : ∀ β ∈ Y, ∀ ρ, c ρ β = if ρ = r β then 1 else 0
  adj : ∀ β ∈ Y, ∀ ρ, (P (r β) ρ : ℂ) = ∑ i, c ρ (β - er i)
  cA : ∀ β ∈ Y, ∀ β', c (r β) β' = A β β'
  sumCoeffEqShiftSum : ∀ β ∈ Y, ∀ β', ((P (r β)).sum fun ρ m => (m : ℂ) * c ρ β') = ∑ i, A (β - er i) β'
  orth : Orth A
  cl : ∀ η > (0 : ℝ), ∀ F : Finset (W n), ∃ C, ∀ γ, Gap C γ → ∀ ρ, ∑ a ∈ F, ‖c ρ (γ + a)‖ ^ 2 ≤ 1 + η
  f1 : ∃ η > (0 : ℝ), ∃ C, ∀ β ρ, Gap C β → ‖c ρ β - 1‖ ≤ η → β ∈ Y
  int : ∀ ρ β, ∃ z : ℤ, (h.coeff.sum fun w a => (a : ℂ) * c ρ (β - w)) = z
  h0 : h ≠ 0
  l2 : ∃ m : ℕ, MemLp (fun t => ev t (Del n ^ m) / ev t h) 2 (dz n)
section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.co (f : IntLaurentPolynomialRing n) (β : W n) : ℂ := fc (fun t => ev t f * g.u t) β
def Gal.J (s : Perm (Fin n)) (γ : W n) : ℂ := fc (fun t => ev t (act s g.h) / ev t g.h) γ
def Gal.Y (e : ℤˣ) : Set (W n) := {β | ∃ ρ, g.k (D.b ρ) = (e : ℤ) • g.Φ β}
end
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterChamberSetting

theorem evInt {α : Type*} {F : Filter α} [F.NeBot] {f : α → ℤ} {z : ℂ}
    (h : Tendsto (fun t => (f t : ℂ)) F (𝓝 z)) : ∃ k : ℤ, z = k ∧ ∀ᶠ t in F, f t = k := by
  have h1 : ∀ᶠ t in F, dist (f t : ℂ) z < 1 / 2 := h (Metric.ball_mem_nhds z (by norm_num))
  obtain ⟨t0, ht0⟩ := h1.exists
  have h2 : ∀ᶠ t in F, f t = f t0 := by
    filter_upwards [h1] with t ht
    have h4 : dist (f t : ℂ) (f t0 : ℂ) < 1 := by
      calc _ ≤ dist (f t : ℂ) z + dist (f t0 : ℂ) z := dist_triangle_right _ _ _
        _ < 1 := by linarith
    rw [Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at h4
    have h3 : |(f t - f t0 : ℤ)| < 1 := by exact_mod_cast h4
    rw [abs_lt] at h3; omega
  have h5 : Tendsto (fun t => (f t : ℂ)) F (𝓝 (f t0 : ℂ)) :=
    tendsto_const_nhds.congr' (h2.mono fun t ht => by simp [ht])
  exact ⟨f t0, tendsto_nhds_unique h h5, h2⟩

theorem tl (U : Ultrafilter ℕ) (f : ℕ → ℂ) (M : ℝ) (h : ∀ᶠ t in (U : Filter ℕ), ‖f t‖ ≤ M) :
    Tendsto f U (𝓝 (lim (Filter.map f U))) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (U.map f)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact h.mono fun t ht => by simpa using ht)
  exact le_nhds_lim ⟨x, by simpa using hx⟩

theorem mul_le_finsupp_inner {B : Type} (f g : B →₀ ℤ) (hf : ∀ b, 0 ≤ f b) (hg : ∀ b, 0 ≤ g b) (b : B) :
    f b * g b ≤ f.sum fun ρ m => m * g ρ := by
  by_cases hb : b ∈ f.support
  · exact Finset.single_le_sum (f := fun ρ => f ρ * g ρ) (fun i _ => mul_nonneg (hf i) (hg i)) hb
  · rw [Finsupp.notMem_support_iff.1 hb, zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hg i)

theorem sum_le_finsupp_inner_self {B : Type} (f : B →₀ ℤ) (hf : ∀ b, 0 ≤ f b) :
    (f.sum fun _ m => m) ≤ f.sum fun ρ m => m * f ρ := by
  apply Finset.sum_le_sum
  intro i _
  rcases (hf i).eq_or_lt with h | h
  · simp [← h]
  · have : 1 ≤ f i := h
    nlinarith

theorem inner_coeff_eq_sum_sum {n : ℕ} {B : Type} (X : Cx n B) (x y : W n) (hx : x ∈ X.Y) (hy : y ∈ X.Y) :
    (((X.P (X.r x)).sum fun ρ m => m * X.P (X.r y) ρ : ℤ) : ℂ) =
      ∑ j, ∑ i, X.A (x - er i) (y - er j) := by
  rw [Finsupp.sum, Int.cast_sum]
  simp only [Int.cast_mul, X.adj y hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← X.sumCoeffEqShiftSum x hx]; rfl

theorem tendsto_orthonormal_of_gap {n : ℕ} {A : W n → W n → ℂ} (ho : Orth A) {F : Filter ℕ} {γ : ℕ → W n}
    (hg : ∀ C, ∀ᶠ t in F, Gap C (γ t)) (a a' : W n) :
    Tendsto (fun t => A (γ t + a) (γ t + a')) F (𝓝 (if a = a' then 1 else 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := ho (ε / 2) (by positivity) a a'
  filter_upwards [hg C] with t ht
  rw [Complex.dist_eq]
  exact lt_of_le_of_lt (hC _ ht) (by linarith)

theorem unitVector_inj {n : ℕ} (i j : Fin n) : er i = er j ↔ i = j := by
  constructor
  · intro h
    have := congrFun h i
    simp only [er, Pi.single_apply] at this
    by_contra hc
    simp [hc] at this
  · rintro rfl; rfl

def cnt {n : ℕ} (β β' : W n) : ℕ := ∑ j, ∑ i, if β - er i = β' - er j then 1 else 0

theorem LI_one_unitVector_of_mem {n : ℕ} {I : Finset (Fin n)} {r : Fin n} (h : r ∈ I) : IsSupportedWeightOfDegree I 1 (er r) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have : i ≠ r := fun e => hi (e ▸ h)
    simp [er, this]
  · simp [er]

end UltrafilterChamberSetting
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterChamberSetting

structure BoundaryUltrafilterData (n : ℕ) (B : Type) where
  X : Cx n B
  U : Ultrafilter ℕ
  γ : ℕ → W n
  l : Fin n → ℝ
  hl : ∃ i, 0 < l i
  hg : ∀ C, ∀ᶠ t in (U : Filter ℕ), Gap C (γ t)
  hY : ∀ β : W n, 0 < ∑ i, l i * β i → ∀ᶠ t in (U : Filter ℕ), γ t + β ∈ X.Y
  hn : ∀ᶠ t in (U : Filter ℕ), γ t ∉ X.Y

variable {n : ℕ} {B : Type} (S : BoundaryUltrafilterData n B)

theorem BoundaryUltrafilterData.ne (S : BoundaryUltrafilterData n B) : (Finset.univ : Finset (Fin n)).Nonempty := ⟨S.hl.choose, Finset.mem_univ _⟩
def BoundaryUltrafilterData.lam : ℝ := Finset.univ.sup' S.ne S.l
def BoundaryUltrafilterData.I : Finset (Fin n) := Finset.univ.filter fun i => S.l i = S.lam
def BoundaryUltrafilterData.r : Fin n := (Finset.exists_mem_eq_sup' S.ne S.l).choose
def BoundaryUltrafilterData.Good (a : W n) : Prop := ∀ᶠ t in (S.U : Filter ℕ), S.γ t + a ∈ S.X.Y
def BoundaryUltrafilterData.P (β : W n) (t : ℕ) : B →₀ ℤ := S.X.P (S.X.r (S.γ t + β))
def BoundaryUltrafilterData.IsAdmissibleBasisChoice (t : ℕ) (ρ : B) : Prop :=
  1 ≤ S.P (er S.r) t ρ ∧ ∀ i, S.Good (er S.r - er i) → ρ ≠ S.X.r (S.γ t + (er S.r - er i))
def BoundaryUltrafilterData.ρ (t : ℕ) : B := @Classical.epsilon B ⟨S.X.r 0⟩ (S.IsAdmissibleBasisChoice t)
def BoundaryUltrafilterData.v (a : W n) : ℂ := lim (Filter.map (fun t => S.X.c (S.ρ t) (S.γ t + a)) S.U)

theorem BoundaryUltrafilterData.le_lam (i : Fin n) : S.l i ≤ S.lam := Finset.le_sup' S.l (Finset.mem_univ i)
theorem BoundaryUltrafilterData.lam_pos : 0 < S.lam := lt_of_lt_of_le S.hl.choose_spec (S.le_lam _)
theorem BoundaryUltrafilterData.r_mem : S.r ∈ S.I := by
  simp only [BoundaryUltrafilterData.I, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((Finset.exists_mem_eq_sup' S.ne S.l).choose_spec.2).symm
theorem BoundaryUltrafilterData.not_good_zero : ¬ S.Good 0 := by
  intro h
  obtain ⟨t, h1, h2⟩ := (S.hn.and h).exists
  simp at h2; exact h1 h2
theorem BoundaryUltrafilterData.lsum {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) : ∑ i, S.l i * (β i : ℝ) = S.lam := by
  have : ∀ i, S.l i * (β i : ℝ) = S.lam * β i := by
    intro i
    by_cases hi : i ∈ S.I
    · simp only [BoundaryUltrafilterData.I, Finset.mem_filter] at hi; rw [hi.2]
    · rw [hb.1 i hi]; simp
  simp only [this, ← Finset.mul_sum]
  have h2 : ∑ i, (β i : ℝ) = 1 := by exact_mod_cast hb.2
  rw [h2, mul_one]
theorem BoundaryUltrafilterData.goodLI {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) : S.Good β :=
  S.hY β (by rw [S.lsum hb]; exact S.lam_pos)
theorem BoundaryUltrafilterData.goodLI' {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) {i : Fin n} (hi : i ∉ S.I) :
    S.Good (β - er i) := by
  apply S.hY
  have e : ∑ k, S.l k * (((β - er i) k : ℤ) : ℝ) = S.lam - S.l i := by
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, S.lsum hb]
    congr 1
    simp [er, Pi.single_apply]
  rw [e]
  have : S.l i ≠ S.lam := by simpa [BoundaryUltrafilterData.I] using hi
  exact sub_pos.2 (lt_of_le_of_ne (S.le_lam i) this)
theorem BoundaryUltrafilterData.good_basisWeight_r : S.Good (er S.r) := S.goodLI (LI_one_unitVector_of_mem S.r_mem)

theorem BoundaryUltrafilterData.eventually_norm_coeff_le_two (a : W n) : ∀ᶠ t in (S.U : Filter ℕ), ∀ ρ, ‖S.X.c ρ (S.γ t + a)‖ ≤ 2 := by
  obtain ⟨C, hC⟩ := S.X.cl 1 one_pos {a}
  filter_upwards [S.hg C] with t ht ρ
  have h := hC _ ht ρ
  simp only [Finset.sum_singleton] at h
  nlinarith [norm_nonneg (S.X.c ρ (S.γ t + a))]
theorem BoundaryUltrafilterData.vT (a : W n) : Tendsto (fun t => S.X.c (S.ρ t) (S.γ t + a)) S.U (𝓝 (S.v a)) :=
  tl S.U _ 2 ((S.eventually_norm_coeff_le_two a).mono fun t h => h _)

theorem BoundaryUltrafilterData.ipT {β β' : W n} (hb : S.Good β) (hb' : S.Good β') :
    ∀ᶠ t in (S.U : Filter ℕ), ((S.P β t).sum fun ρ m => m * S.P β' t ρ) = (cnt β β' : ℤ) := by
  have hc : (cnt β β' : ℂ) = ∑ j, ∑ i, (if β - er i = β' - er j then 1 else 0 : ℂ) := by
    unfold cnt; push_cast; rfl
  have hT : Tendsto (fun t => (((S.P β t).sum fun ρ m => m * S.P β' t ρ : ℤ) : ℂ)) S.U
      (𝓝 (cnt β β' : ℂ)) := by
    rw [hc]
    refine (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
      tendsto_orthonormal_of_gap S.X.orth S.hg (β - er i) (β' - er j)).congr' ?_
    filter_upwards [hb, hb'] with t h h'
    rw [BoundaryUltrafilterData.P, BoundaryUltrafilterData.P, inner_coeff_eq_sum_sum S.X _ _ h h']
    simp only [add_sub_assoc]
  obtain ⟨k, hk, hev⟩ := evInt hT
  have : (cnt β β' : ℤ) = k := by exact_mod_cast hk
  rw [this]; exact hev

theorem BoundaryUltrafilterData.eventually_exists_admissible_index : ∀ᶠ t in (S.U : Filter ℕ), ∃ ρ, S.IsAdmissibleBasisChoice t ρ := by
  by_contra hc
  have hc' := Ultrafilter.eventually_not.2 hc
  have hGe : S.Good (er S.r) := S.good_basisWeight_r
  have F2 : ∀ᶠ t in (S.U : Filter ℕ), ∀ i, S.Good (er S.r - er i) →
      S.γ t + (er S.r - er i) ∈ S.X.Y := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : S.Good (er S.r - er i)
    · exact hi.mono fun t ht _ => ht
    · exact Filter.Eventually.of_forall fun t h => absurd h hi
  let δ : ℕ → ℝ := fun t => ∑ i, if S.Good (er S.r - er i) then
    ‖S.X.A (S.γ t + (er S.r - er i)) (S.γ t + 0)‖ else 0
  have hδ : Tendsto δ S.U (𝓝 0) := by
    have : Tendsto δ S.U (𝓝 (∑ i : Fin n, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hi : S.Good (er S.r - er i)
      · simp only [if_pos hi]
        have hne : er S.r - er i ≠ 0 := fun h0 => S.not_good_zero (h0 ▸ hi)
        have := (tendsto_orthonormal_of_gap S.X.orth S.hg (er S.r - er i) 0).norm
        rwa [if_neg hne, norm_zero] at this
      · simp only [if_neg hi]; exact tendsto_const_nhds
    simpa using this
  have hS : Tendsto (fun t => (S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)) S.U
      (𝓝 1) := by
    have h1 : Tendsto (fun t => ∑ i, S.X.A (S.γ t + (er S.r - er i)) (S.γ t + 0)) S.U
        (𝓝 (∑ i, if er S.r - er i = 0 then (1:ℂ) else 0)) :=
      tendsto_finsetSum _ fun i _ => tendsto_orthonormal_of_gap S.X.orth S.hg (er S.r - er i) 0
    have h2 : (∑ i, if er S.r - er i = (0 : W n) then (1:ℂ) else 0) = 1 := by
      simp [sub_eq_zero, unitVector_inj]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hGe] with t h
    rw [BoundaryUltrafilterData.P, S.X.sumCoeffEqShiftSum _ h]
    simp only [add_zero, add_sub_assoc]
  have hip := S.ipT hGe hGe
  have hB : ∀ᶠ t in (S.U : Filter ℕ), ‖(S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)‖
      ≤ (cnt (er S.r) (er S.r) : ℝ) * δ t := by
    filter_upwards [hc', F2, hip] with t hct hF ht
    push Not at hct
    have hb : ∀ ρ ∈ (S.P (er S.r) t).support, ‖S.X.c ρ (S.γ t)‖ ≤ δ t := by
      intro ρ hρ
      have h1 : 1 ≤ S.P (er S.r) t ρ := by
        have h0 : S.P (er S.r) t ρ ≠ 0 := Finsupp.mem_support_iff.1 hρ
        have hp : 0 ≤ S.P (er S.r) t ρ := S.X.Pp _ _
        omega
      have := hct ρ
      simp only [BoundaryUltrafilterData.IsAdmissibleBasisChoice] at this
      push Not at this
      obtain ⟨i, hi, rfl⟩ := this h1
      rw [S.X.cA _ (hF i hi)]
      have := Finset.single_le_sum (f := fun i => if S.Good (er S.r - er i) then
          ‖S.X.A (S.γ t + (er S.r - er i)) (S.γ t + 0)‖ else 0)
        (fun j _ => by split_ifs <;> simp) (Finset.mem_univ i)
      simp only [if_pos hi] at this
      refine le_trans (le_of_eq ?_) this
      simp
    calc ‖(S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)‖
        ≤ ∑ ρ ∈ (S.P (er S.r) t).support, ‖(S.P (er S.r) t ρ : ℂ) * S.X.c ρ (S.γ t)‖ := by
          rw [Finsupp.sum]; exact norm_sum_le _ _
      _ ≤ ∑ ρ ∈ (S.P (er S.r) t).support, (S.P (er S.r) t ρ : ℝ) * δ t := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hp : (0 : ℝ) ≤ (S.P (er S.r) t ρ : ℝ) := by exact_mod_cast S.X.Pp _ ρ
          rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left (hb ρ hρ) hp
      _ = (((S.P (er S.r) t).sum fun _ m => m : ℤ) : ℝ) * δ t := by
          rw [Finsupp.sum, Int.cast_sum, Finset.sum_mul]
      _ ≤ (cnt (er S.r) (er S.r) : ℝ) * δ t := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => by split_ifs <;> simp)
          have := sum_le_finsupp_inner_self (S.P (er S.r) t) (S.X.Pp _)
          have h5 := this.trans ht.le
          exact_mod_cast h5
  have hB0 : Tendsto (fun t => (cnt (er S.r) (er S.r) : ℝ) * δ t) S.U (𝓝 0) := by
    simpa using hδ.const_mul (cnt (er S.r) (er S.r) : ℝ)
  have e1 : ∀ᶠ t in (S.U : Filter ℕ),
      dist ((S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)) 1 < 1 / 2 :=
    hS (Metric.ball_mem_nhds _ (by norm_num))
  have e2 : ∀ᶠ t in (S.U : Filter ℕ), dist ((cnt (er S.r) (er S.r) : ℝ) * δ t) 0 < 1 / 2 :=
    hB0 (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and hB)).exists
  rw [Complex.dist_eq] at h1
  rw [Real.dist_eq, sub_zero] at h2
  have k := norm_sub_norm_le (1 : ℂ) ((S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t))
  rw [norm_sub_rev, norm_one] at k
  linarith [le_abs_self ((cnt (er S.r) (er S.r) : ℝ) * δ t)]

theorem BoundaryUltrafilterData.ρspec : ∀ᶠ t in (S.U : Filter ℕ), S.IsAdmissibleBasisChoice t (S.ρ t) :=
  S.eventually_exists_admissible_index.mono fun t h => Classical.epsilon_spec h

end UltrafilterChamberSetting
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterChamberSetting
variable {n : ℕ} {B : Type} (S : BoundaryUltrafilterData n B)

theorem BoundaryUltrafilterData.neq_ev {a : W n} (ha : S.Good a) :
    ∀ᶠ t in (S.U : Filter ℕ), S.ρ t ≠ S.X.r (S.γ t + a) := by
  by_contra hc
  have hc' : ∀ᶠ t in (S.U : Filter ℕ), S.ρ t = S.X.r (S.γ t + a) := by
    have := Ultrafilter.eventually_not.2 hc; simpa using this
  by_cases hex : ∃ i, a = er S.r - er i
  · obtain ⟨i, rfl⟩ := hex
    obtain ⟨t, h1, h2⟩ := (hc'.and S.ρspec).exists
    exact h2.2 i ha h1
  · push Not at hex
    have hT : Tendsto (fun t => ((S.P (er S.r) t (S.X.r (S.γ t + a)) : ℤ) : ℂ)) S.U (𝓝 0) := by
      have h1 : Tendsto (fun t => ∑ i, S.X.A (S.γ t + a) (S.γ t + (er S.r - er i))) S.U
          (𝓝 (∑ i : Fin n, (0:ℂ))) :=
        tendsto_finsetSum _ fun i _ => by
          have := tendsto_orthonormal_of_gap S.X.orth S.hg a (er S.r - er i); rwa [if_neg (hex i)] at this
      rw [Finset.sum_const_zero] at h1
      refine h1.congr' ?_
      filter_upwards [S.good_basisWeight_r, ha] with t h h'
      rw [BoundaryUltrafilterData.P, S.X.adj _ h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S.X.cA _ h', add_sub_assoc]
    obtain ⟨k, hk, hev⟩ := evInt hT
    have k0 : k = 0 := by exact_mod_cast hk.symm
    obtain ⟨t, h1, h2, h3⟩ := (hc'.and (S.ρspec.and hev)).exists
    have := h2.1; rw [h1, h3, k0] at this; omega

theorem BoundaryUltrafilterData.v_eq_zero_of_good {a : W n} (ha : S.Good a) : S.v a = 0 := by
  refine tendsto_nhds_unique (S.vT a) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ha, S.neq_ev ha] with t h h'
  rw [S.X.e3 _ h, if_neg h']

theorem BoundaryUltrafilterData.exists_nat_sum_eq_eventually_coeff {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) : ∃ k : ℕ, ∑ i ∈ S.I, S.v (β - er i) = k ∧
    ∀ᶠ t in (S.U : Filter ℕ), S.P β t (S.ρ t) = k := by
  have hs : ∑ i ∈ S.I, S.v (β - er i) = ∑ i, S.v (β - er i) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => S.v_eq_zero_of_good (S.goodLI' hb hi)
  have hT : Tendsto (fun t => ((S.P β t (S.ρ t) : ℤ) : ℂ)) S.U (𝓝 (∑ i ∈ S.I, S.v (β - er i))) := by
    rw [hs]
    refine (tendsto_finsetSum _ fun i _ => S.vT (β - er i)).congr' ?_
    filter_upwards [S.goodLI hb] with t h
    rw [BoundaryUltrafilterData.P, S.X.adj _ h]
    simp only [add_sub_assoc]
  obtain ⟨k, hk, hev⟩ := evInt hT
  have k0 : 0 ≤ k := by
    obtain ⟨t, ht⟩ := hev.exists
    rw [← ht]; exact S.X.Pp _ _
  refine ⟨k.toNat, ?_, hev.mono fun t ht => ?_⟩
  · rw [hk]; exact_mod_cast (Int.toNat_of_nonneg k0).symm
  · rw [ht]; omega

theorem BoundaryUltrafilterData.pair {β β' : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) (hb' : IsSupportedWeightOfDegree S.I 1 β') :
    ∃ k k' : ℕ, ∑ i ∈ S.I, S.v (β - er i) = k ∧ ∑ i ∈ S.I, S.v (β' - er i) = k' ∧
      k * k' ≤ cnt β β' := by
  obtain ⟨k, hk, hev⟩ := S.exists_nat_sum_eq_eventually_coeff hb
  obtain ⟨k', hk', hev'⟩ := S.exists_nat_sum_eq_eventually_coeff hb'
  obtain ⟨t, h1, h2, h3⟩ := (hev.and (hev'.and (S.ipT (S.goodLI hb) (S.goodLI hb')))).exists
  have := mul_le_finsupp_inner (S.P β t) (S.P β' t) (S.X.Pp _) (S.X.Pp _) (S.ρ t)
  rw [h1, h2, h3] at this
  exact ⟨k, k', hk, hk', by exact_mod_cast this⟩

end UltrafilterChamberSetting

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LinearExpansionPositivity
variable {R B : Type} [CommRing R] (D : Dat R B)

def tl : R →ₗ[ℤ] R := D.θ.toAddMonoidHom.toIntLinearMap

@[simp] theorem involutionLinear_apply (x : R) : tl D x = D.θ x := rfl

def cf (c : B) : R →ₗ[ℤ] ℤ := Finsupp.lapply c ∘ₗ D.b.repr.toLinearMap

@[simp] theorem basisCoeff_apply (c : B) (x : R) : cf D c x = D.b.repr x c := rfl

end LinearExpansionPositivity

end SchurFunctorLifts
end
end
