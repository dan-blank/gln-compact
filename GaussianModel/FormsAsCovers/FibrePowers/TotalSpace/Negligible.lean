import GaussianModel.FormsAsCovers.FibrePowers.Main
import GaussianModel.FormsAsCovers.FibrePowers.Comparison.Negligible

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent QuaternionForms MulOpposite
open Grand.Variety (late Consts Serves excess ideal)
open Grand.Variety.Cover (Row)
open Grand.Volume (Exact sp finsetSpan_le)
open scoped Pointwise Grand.Volume

section
open Grand.Variety Grand.Volume
variable {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {N A : Finset F} {Λ θ ε : ℝ}

theorem frac_of_excess {m : ℕ} (sep : Volume.Sep N A) (one : 1 ∈ A) (l : 0 < Λ) (m0 : 0 < m) (ex : excess K Λ ((N : Set F) * (A : Set F)) A < θ) (full : 1 - θ ≤ excess K Λ (A : Set F) ∅) :
    Frac K ((m + 2) * θ + (m : ℝ)⁻¹) N A := by
  obtain ⟨σ, mem, rank, g, y, small, fix, h⟩ := exists_denominator (K := K) N.finite_toSet A.finite_toSet A.finite_toSet (fun s m t k => sep s m t (by simpa using k)) l ex m0
  have back {x} (m : x ∈ sp K A) : g⁻¹ • x ∈ sp K A :=
    inv_smul_eq_iff.2 (copy_eq fun s m => fix s (.inl m)).symm ▸ hull_smul_mono_perm (S := {x}) (finsetSpan_le.2 (by simpa)) g⁻¹ (Submodule.subset_span (by simp))
  have off : Volume.Sep {g⁻¹ • σ} N := by simpa [Volume.Sep] using fun s m => by simpa using (h s m).1.symm.smul g⁻¹
  obtain ⟨c, le, unit⟩ := exists_isUnit_add (K := K) (g⁻¹ • σ)
  obtain ⟨j, f, off'⟩ := off.exists_copy {Variety.emb K F c}
  simp only [Volume.Sep, Finset.smul_finset_singleton, Finset.mem_singleton, forall_eq] at off off' f
  obtain ⟨z, u, u', sum⟩ := exists_ideal_sup K (g⁻¹ • y) (j • Variety.emb K F c)
  refine ⟨1, g⁻¹ • σ + j • Variety.emb K F c, z, by simpa, ?_, by rwa [← f, ← smul_add, QuaternionForms.isUnit_copy_iff],
    by simpa [Volume.Sep] using fun s m => ((off s m).add (off' s m)).symm, fun s m => ?_⟩
  · simp only [rank_smul, OpHom.rank_map] at sum le; linarith
  obtain ⟨x, i, _, ⟨t, rfl⟩, eq⟩ := Submodule.mem_sup.1 (h s m).2
  refine ⟨g⁻¹ • x, by simpa using back i, (mem_ideal (K := K)).1 ?_⟩
  rw [mul_add, ← (off' s m).commute, show s * g⁻¹ • σ = g⁻¹ • x + g⁻¹ • y * g⁻¹ • t by simpa using congrArg (g⁻¹ • ·) eq.symm, add_assoc, add_sub_cancel_left]
  exact add_mem (u (by simp)) (u' (by simp))

end

theorem Factor.tilt_prod_le (𝓕 : Factor) {α : Type} (s : Finset α) {X : α → Sys 𝓕.F} {δ : ℝ} (h : ∀ a, (X a).Over 𝓕.k ⊤ ∧ 𝓕.H.tilt (X a) 1 ≤ δ) :
    𝓕.H.tilt (∏ a ∈ s, X a) 1 ≤ 2 * s.card * δ := by
  induction s using Finset.cons_induction with
  | empty => simp [Sizes.tilt_one _ zero_le_one]
  | cons a s _ ih =>
    grw [Finset.prod_cons, mul_comm, 𝓕.H.tilt_mul_le_two (.prod fun a _ => (h a).1) (h a).1 zero_le_one, ih, (h a).2, Finset.card_cons]
    exact le_of_eq (by push_cast; ring)

variable {J J' : Type} [Fintype J] [Fintype J'] {𝓕 : J → Factor} {δ : ℝ}

variable (𝓕) in
theorem exists_frac (d : 0 < δ) : ∃ η > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Flow k} (𝓚 : Compositum 𝓕 φ) (R : Finset (Op Ω)),
    𝓚.smallness.TinySet η R → ∃ N : ∀ j, Sys (𝓕 j).F, (∀ j, (N j).Over (𝓕 j).k ⊤ ∧ (𝓕 j).H.tilt (N j) 1 ≤ δ) ∧
      ∀ V : Finset (Op Ω), Row k (𝓚.prod N) V → Frac (Op k.lin) δ R V := by
  obtain ⟨m, big⟩ := exists_nat_one_div_lt (half_pos d)
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (half_pos d) (m + 3)
  obtain ⟨T, T0, _, C, C0, rays⟩ := hasRays 𝓕 (θ / 4) (by positivity) (δ / 3) (by positivity) 1
  obtain ⟨M, many⟩ := exists_nat_gt C
  have M0 := C0.trans many
  obtain ⟨η, η0, l₁, l₂, l₃⟩ : ∃ η > 0, η ≤ θ / 4 / (C + 1) ∧ η ≤ δ / 3 / (2 * M) ∧ η ≤ 1 / (max T 1 * (2 * M)) := by
    simp only [← le_min_iff]; exact ⟨_, by positivity, le_rfl⟩
  refine ⟨η, η0, fun {Ω _ _ _ k _ φ} 𝓚 B ⟨P, A, rep, mem, sub, o, Z, z, cov⟩ => ?_⟩
  have r := Exact.rich k
  have y := 𝓚.over_prod (z · |>.1)
  have pow j (i : ℕ) : (𝓕 j).H.tilt (Z j ^ i) 1 ≤ 2 * i * η := by simpa using (𝓕 j).tilt_prod_le (.range i) fun _ => z j
  obtain ⟨μ, μ1, L, V, v, one, rich, size, few⟩ := rays 𝓚 r (Z ^ M) fun j => ⟨(z j).1.pow M, by
    grw [Pi.pow_apply, Sizes.tilt_le_max _ _ T0.le, pow, l₃]; exact le_of_eq (by field_simp)⟩
  have μ0 := one_pos.trans_le μ1
  replace rich : (1 - θ / 4) * μ ≤ (𝓚.prod (∏ l ∈ .range L, V l ^ 2 ^ l)).hull k μ := by
    refine le_trans (by simpa using rich 0) ?_
    obtain _ | L := L
    · simp [one 0]
    · rw [Finset.prod_range_succ', map_mul, pow_zero, pow_one, map_prod]
      exact hull_le_mul_left r (𝓚.over_prod (v 0)) (.prod fun l _ => map_pow 𝓚.prod _ _ ▸ (𝓚.over_prod (v _)).pow _) μ0.le
  generalize ∏ l ∈ .range L, V l ^ 2 ^ l = R at rich size few
  have oR := 𝓚.over_prod fun j => (size j).over
  have x (i : ℕ) := (y.pow i).mul oR
  have l := mul_pos μ0 C0
  rw [map_mul, map_pow, mul_comm C] at few
  obtain ⟨i, le, step⟩ := Finset.exists_lt_of_sum_lt (s := .range M) (g := fun _ => θ / 4 * μ)
    (f := fun i => (𝓚.prod Z ^ (i + 1) * 𝓚.prod R).hull k (μ * C) - (𝓚.prod Z ^ i * 𝓚.prod R).hull k (μ * C)) <| by
      rw [Finset.sum_range_sub fun i => (𝓚.prod Z ^ i * 𝓚.prod R).hull k (μ * C), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linear_combination few + (𝓚.prod Z ^ 0 * 𝓚.prod R).hull_nonneg (k := k) l.le + θ / 4 * μ * many
  rw [Finset.mem_range] at le
  replace few : (𝓚.prod Z ^ (i + 1) * 𝓚.prod R).hull k (μ * C) ≤ θ / 4 * (μ * C) := by
    refine (hull_le_mul_left r (x _) (y.pow (M - (i + 1))) l.le).trans ?_
    rwa [← mul_assoc, pow_sub_mul_pow _ le]
  refine ⟨Z ^ i * R, fun j => ⟨((z j).1.pow i).mul (size j).over, ((𝓕 j).H.tilt_mul_le_two ((z j).1.pow i) (size j).over zero_le_one).trans ?_⟩, fun V row => ?_⟩
  · grw [pow, le.le, l₂, (size j).le zero_le_one]; exact le_of_eq (by field)
  rw [map_mul, map_pow] at row
  obtain ⟨g, sep⟩ := Volume.exists_sep V A
  replace row : Row k (𝓚.prod Z ^ i * 𝓚.prod R) (g • V : Finset _) := by rw [Finset.coe_smul_finset]; exact row.copy g
  have sum := Variety.excess_add_le (K := Op k.lin) μ0 C0 ((A : Set (Op Ω)) * ((g • V : Finset _) : Set (Op Ω))) (g • V : Finset _)
  rw [Set.union_eq_right.2 (Set.subset_mul_right _ mem), ((Row.of_rep rep (Finset.one_subset.2 mem)).mul sep.symm row).excess_eq (o.mul (x i)) l, row.excess_eq (x i) l] at sum
  refine inv_smul_smul g V ▸ (((frac_of_excess (K := Op k.lin) (θ := θ) sep.symm row.one_mem μ0 m.succ_pos ?_ ?_).copy_right g⁻¹).subset sub).mono
    (by push_cast; rw [← one_div]; linarith)
  · have := cov.mono l₁ _ (x i) _ l.le
    rw [← mul_assoc (𝓚.prod _), ← pow_succ'] at this
    grw [le_sub_iff_add_le.2 sum, this]
    generalize (𝓚.prod Z ^ (i + 1) * 𝓚.prod R).hull k (μ * C) = a, (𝓚.prod Z ^ i * 𝓚.prod R).hull k (μ * C) = b at step few ⊢
    field_simp
    linear_combination 4 * C * step + 4 * few + θ * l
  · rw [row.excess_eq (x i) μ0, le_div_iff₀ μ0]; linarith [hull_le_mul_left r oR (y.pow i) μ0.le, mul_pos θ0 μ0]

section
variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {φ₀ : Flow k₀} {φ : Flow k} {g : J' → J}

variable (g) in
structure Link (𝓑 : Compositum (fun b => 𝓕 (g b)) φ₀) (𝓚 : Compositum 𝓕 φ) where
  σ : SitedFieldEmbedding F Ω
  const {ι : Type} [Finite ι] {A : F.Sub ι} : k₀ A → k (σ A)
  same (b) {ι : Type} [Finite ι] (A : (𝓕 (g b)).F.Sub ι) : σ (𝓑.emb b A) = 𝓚.emb (g b) A

end

variable (𝓕) in
theorem exists_tinySet_map (g : J' → J) (d : 0 < δ) : ∃ η > 0, ∀ {F Ω : Lin} [Tensor F] [Complete F] [Products F] [Tensor Ω] [Complete Ω] [Products Ω] {k₀ : SubField F}
    {k : SubField Ω} [Exact k₀] [Exact k] {φ₀ : Flow k₀} {φ : Flow k} {𝓑 : Compositum (fun b => 𝓕 (g b)) φ₀} {𝓚 : Compositum 𝓕 φ} (L : Link g 𝓑 𝓚) {R},
      𝓑.smallness.TinySet η R → 𝓚.smallness.TinySet δ (OpHom.ofFEmb L.σ '' R) := by
  classical
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt d (2 * Fintype.card J' + 1)
  refine (exists_frac (fun b => 𝓕 (g b)) e).imp fun η => .imp_right fun h F Ω _ _ _ _ _ _ k₀ k _ _ _ _ 𝓑 𝓚 L R ⟨X, A, rep, mem, sub, tiny⟩ => ?_
  obtain ⟨N, n, frac⟩ := h 𝓑 A ⟨X, A, rep, mem, subset_rfl, tiny⟩
  obtain ⟨Q, V, q, r, o⟩ := Volume.exists_rep (𝓑.over_prod (n · |>.1))
  have one {A : Finset (Op F)} (m : 1 ∈ A) : 1 ∈ A.image (OpHom.ofFEmb L.σ) := Finset.mem_image.2 ⟨1, m, map_one _⟩
  have each j b : let X := Pi.mulSingle (M := fun j => Sys (𝓕 j).F) (g b) (N b) j; X.Over (𝓕 j).k ⊤ ∧ (𝓕 j).H.tilt X 1 ≤ ε := by
    obtain rfl | ne := eq_or_ne j (g b)
    exacts [by simpa using n b, by simp [ne, Sizes.tilt_one _ zero_le_one, e.le]]
  refine ⟨_, _, rep_emb L.const rep, one mem, by grw [sub]; simp, over_emb L.const tiny.1, ∏ b, Pi.mulSingle (g b) (N b), fun j => ?_, fun M m Λ l => ?_⟩
  · rw [Finset.prod_apply]; exact ⟨.prod fun b _ => (each j b).1, ((𝓕 j).tilt_prod_le _ (each j)).trans (by rw [Finset.card_univ]; linarith)⟩
  grw [(Vol.covers_of_frac ((frac V ⟨Q, V, q, r, o, rfl⟩).emb L.const) (rep_emb L.const rep) (rep_emb L.const r) (one mem) (one o)).mono (δ := δ)
    (lt.le.trans' (le_mul_of_one_le_left e.le (by simp))) M m Λ l, map_mul, mul_right_comm,
    Sys.hull_mul_const (Exact.rich k) ((over_emb L.const (𝓑.over_prod (n · |>.1))).mul m).source (const_emb L.const q) l, 𝓑.prod_apply, map_prod, map_prod]
  refine le_of_eq (congrArg (fun X => (X * M).hull k Λ + _) (Finset.prod_congr rfl fun b _ => ?_))
  rw [𝓚.prod_single, ← (N b).sys_source]; simp only [sysMap_sys, L.same]

end FormsAsCovers.Powers
