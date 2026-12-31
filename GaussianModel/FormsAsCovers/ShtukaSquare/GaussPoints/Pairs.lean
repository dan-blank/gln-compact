import GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Limit

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 Matrix
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Laurent (lin)
open GaussianFoundations.Integers (constants)
open QuaternionForms (VField)
open FormsAsCovers.Blur.Contact (red Exact Lossless IsContact mirror)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {p : Nat.Primes} {𝕜 : Residue (matrices L) p} {ε : ℝ}

variable (L n) in
structure GenericityCondition where
  t : Code L n
  K : Set (Fin n → 𝔸)
  compact : IsCompact K
  S : Set (Nat.Primes × GL (Fin n) 𝔸)
  mem : S ∈ cofinite ×ˢ recedingFilter n
  δ : ℝ
  pos : 0 < δ

structure Centre.Meets (x : Centre n 𝕜) (d : GenericityCondition L n) : Prop where
  far : (p, x.g) ∈ d.S
  inj : Set.InjOn (res p (integerLift x.red)) (address x.g ⁻¹' d.K)
  le : d.t.test.value 𝕜.neutral (𝕜.farModel x.g (integerLift x.red) x.scale) ≤ genericCount (matrices L) d.t.test + d.δ

theorem eventually_le_value (t : FarTest L n) (z : 0 < ε) : ∀ᶠ q in cofinite ×ˢ recedingFilter n, ∀ (𝕜 : Residue (matrices L) q.1) (x : Centre n 𝕜), x.g = q.2 →
    genericCount (matrices L) t - ε ≤ t.value 𝕜.neutral (𝕜.farModel x.g (integerLift x.red) x.scale) := by
  refine ((eventually_all.2 fun s => eventually_isLow_of_compact (t.label s).1.hasCompactSupport).prod_mk
    (eventually_stableRecedingFilter.1 ((tendsto_leastCount (matrices L) t).eventually_const_le (sub_lt_self _ z)))).mono ?_
  rintro ⟨p, g⟩ ⟨low, l⟩ 𝕜 x (e : _ = g)
  rw [← e] at l
  exact ((l x.linear.stable).trans (x.leastCount_le _ _ x.linear.mem)).trans
    (AreLow.count_le (fun s u m => low s _ _ x.integral (subset_tsupport _ (mem_vectors.1 m))) 𝕜 x.pos (by simpa using x.has))

instance : Preorder (GenericityCondition L n) where
  le d e := ∀ (p) (𝕜 : Residue (matrices L) p) (x : Centre n 𝕜), x.Meets e → x.Meets d
  le_refl _ _ _ _ := id
  le_trans _ _ _ a b _ _ _ h := a _ _ _ (b _ _ _ h)

instance : Nonempty (GenericityCondition L n) := ⟨(exists_code ∅).choose, ∅, isCompact_empty, _, univ_mem, 1, one_pos⟩

theorem exists_code_eq (t : FarTest L n) : ∃ c : Code L n, genericCount (matrices L) c.test = genericCount (matrices L) t ∧
    ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding (Const L) Ω) T, c.test.value j T = t.value j T :=
  (exists_code {t}).imp fun c h => by simp only [← (universal (matrices L) n).x.isGeneric _, h, sum_singleton, implies_true, and_self]

instance : IsDirectedOrder (GenericityCondition L n) := ⟨fun d e => by
  obtain ⟨c, gen, val⟩ := exists_code_eq (d.t.test.sum e.t.test)
  have z := half_pos (lt_min d.pos e.pos)
  have sum := d.t.test.value_sum e.t.test (universal (matrices L) n).x.const (universal (matrices L) n).x.model
  simp only [(universal (matrices L) n).x.isGeneric _] at sum
  refine ⟨⟨c, _, d.compact.union e.compact, _, inter_mem (inter_mem d.mem e.mem) ((eventually_le_value d.t.test z).and (eventually_le_value e.t.test z)), _, z⟩,
    fun p 𝕜 x ⟨a, b, l⟩ => ⟨a.1.1, b.mono fun _ => .inl, ?_⟩, fun p 𝕜 x ⟨a, b, l⟩ => ⟨a.1.2, b.mono fun _ => .inr, ?_⟩⟩ <;>
  · simp only [gen, val, RankTest.value_sum] at l
    linarith [a.2.1 𝕜 x rfl, a.2.2 𝕜 x rfl, min_le_left d.δ e.δ, min_le_right d.δ e.δ]⟩

theorem good_of_meets {I : Type} {𝒰 : Ultrafilter I} {p : I → _} {𝕜 : ∀ i, Residue (matrices L) (p i)} {x : ∀ i, Centre n (𝕜 i)} (h : ∀ d, ∀ᶠ i in 𝒰, (x i).Meets d) : Good 𝒰 x := by
  obtain ⟨d⟩ : Nonempty (GenericityCondition L n) := inferInstance
  have t : Tendsto (fun i => (p i, (x i).g)) 𝒰 (cofinite ×ˢ recedingFilter n) := fun S m => (h { d with S := S, mem := m }).mono fun _ m => m.far
  refine ⟨t.fst, t.snd, fun {K} k => (h { d with K := K, compact := k }).mono fun _ m => m.inj, fun t ε z => ?_⟩
  obtain ⟨c, gen, val⟩ := exists_code_eq t
  exact (h { d with t := c, δ := ε, pos := z }).mono fun _ m => by simpa only [gen, val] using m.le

structure Linked (y x : Centre n 𝕜) (β : Set (GL (Fin n) 𝔸)) (B : ℝ) : Prop where
  out : ∃ l ∈ β, ∃ c, Link y.g x.g y.red x.red l c ∧ (∃ z, 𝕜.Lifts c.g c.α z) ∧ c.Apart B ∧ y.scale * density c.g = x.scale

variable (n) in
theorem exists_apart_swap (B : ℝ) : ∃ K, IsCompact K ∧ ∀ {p g h a b l} {c : Crossing n p}, Link g h a b l c → B ≤ p → Set.InjOn (res p (integerLift b)) (address h ⁻¹' K) → c.swap.Apart B := by
  refine ⟨Set.univ.pi fun _ => Metric.closedBall (0 : ℝ) B ×ˢ (Zhat : Set 𝔸f), isCompact_univ_pi fun _ => (isCompact_closedBall ..).prod isCompact_Zhat,
    fun {p g h a b l c} k le inj => c.swap.apart_iff.2 ⟨le, fun z near dvd => ?_⟩⟩
  have mem (z : Fin n → ℤ) (near : ‖real (address c.h (z ·))‖ ≤ B) i : address h (z ·) i ∈ Metric.closedBall (0 : ℝ) B ×ˢ (Zhat : Set 𝔸f) := by
    rw [← norm_real_twist, ← address_mul, k.second.real_address] at near
    refine ⟨mem_closedBall_zero_iff.2 ((PiLp.norm_apply_le _ i).trans near), ?_⟩
    exact sum_mem (S := Zhat.comap (.snd ℝ 𝔸f)) fun j _ => mul_mem ((mem_integralGL.1 k.second.2).1 i j) (by simp [intCast_mem])
  have := inj (fun i _ => mem z near i) (fun i _ => mem 0 (by simpa [← Pi.zero_def] using (norm_nonneg _).trans near) i) (by
    rw [Grand.Mirror.res_int, Grand.Mirror.res_int, ← cast_dot]; simp only [intCast_ints_apply, ← k.dir, cast_dot]; simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using! dvd)
  simpa [funext_iff] using this

variable (L n) in
abbrev Probe := (k : ℕ) × (Fin k → Pos ⊕ Pos) × (Fin k → Cond n) × (Const L).Sub (Fin k) × (Fin k → Equiv.Perm Site) × Pos

def Probe.drift (c : Probe L n) (y x : Centre n 𝕜) (s : Spot (matrices L) p) : ℝ := Gauss.drift y x s ⟨⟨Fin c.1, Fin c.1, id, c.2.1, c.2.2.1⟩, c.2.2.2.1⟩ c.2.2.2.2.1 c.2.2.2.2.2

theorem exists_probe_drift_eq (t g θ) : ∃ c : Probe L n, ∀ {p} {𝕜 : Residue (matrices L) p} (y x : Centre n 𝕜) s, c.drift y x s = drift y x s t g θ := by
  let e := Fintype.equivFin t.Slots
  refine ⟨⟨_, fun i => t.kind (t.frame (e.symm i)), fun i => t.label (e.symm i), t.coeff.reindex e, fun i => g (t.frame (e.symm i)), θ⟩, fun y x s => ?_⟩
  have a {K : Lin} [Tensor K] (T : _ → _ → K.Sub Unit) : Layout.input ⟨Fin _, Fin _, id, fun i => t.kind (t.frame (e.symm i)), fun i => t.label (e.symm i)⟩ T
      (fun i => g (t.frame (e.symm i))) = (t.input T g).reindex e := by
    ext; simp [Layout.input, spread, directSumSub₂, Layout.kernels, e.symm.surjective.forall]
  have b {K : Lin} [Ranked K] (X Y : K.Sub _) : rk (X.reindex e ⊓ Y.reindex e) = rk (X ⊓ Y) := (congrArg rk (by ext; simp)).trans (rk_reindex e (X ⊓ Y))
  simp only [Probe.drift, drift, a, Spot.count, Lax.map_reindex, b]

variable [NeZero n] {β : Set (GL (Fin n) 𝔸)} {θ : Pos} {X X' : (Sht (matrices L) n).Sub ι}

end FormsAsCovers.Blur.Gauss
