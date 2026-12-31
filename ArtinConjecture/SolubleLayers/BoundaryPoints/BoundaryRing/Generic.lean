import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Content
import ArtinConjecture.SolubleLayers.Algebra.Analysis.Ultrapower
import ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P P.Disc IsUltrametricDist Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {C T σ : Type} [NormedField C] [CommRing T]

theorem exists_extension [IsAlgClosed C] {A : Type} [CommRing A] (f : A →+* T) (hf : f.IsIntegral) (φ : A →+* C)
    (h : RingHom.ker f ≤ RingHom.ker φ) : ∃ x : T →+* C, ∀ a, x (f a) = φ a := by
  algebraize [f]
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal T) h
  have lift {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] (f : R →+* S) (φ : R →+* C) (h : f.IsIntegral)
      (h1 : Function.Injective f) (h2 : Function.Injective φ) : ∃ x : S →+* C, ∀ a, x (f a) = φ a := by
    algebraize [f, φ]
    have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 h1
    have : Module.IsTorsionFree R C := Module.isTorsionFree_iff_algebraMap_injective.2 h2
    have : Algebra.IsAlgebraic R S := Algebra.IsIntegral.isAlgebraic
    exact have x : S →ₐ[R] C := IsAlgClosed.lift; ⟨x, x.commutes⟩
  obtain ⟨x, hx⟩ := lift (Ideal.quotientMap Q f e.ge) φ.kerLift (.tower_top (Ideal.Quotient.mk _) _
    (hf.trans _ _ ((Ideal.Quotient.mk Q).isIntegral_of_surjective Ideal.Quotient.mk_surjective) :))
    (Ideal.quotientMap_injective' e.le) φ.kerLift_injective
  exact ⟨x.comp (Ideal.Quotient.mk Q), fun a => hx (Ideal.Quotient.mk _ a)⟩

variable [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C} [CA.IsCNL T] {O : Over T B} {x : ℕ → O.Pt}

def centre (x : ℕ → O.Pt) : Ideal T where
  carrier := {a | limitNorm x a < 1}
  zero_mem' := (le_of_tendsto' (tendsto_limitNorm x 0) (by simp)).trans_lt one_pos
  add_mem' {a b} ha hb := have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
    (le_of_tendsto_of_tendsto' (tendsto_limitNorm x _) ((tendsto_limitNorm x a).max (tendsto_limitNorm x b))
      fun j => by rw [map_add]; exact norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' a b h := ((limitNorm_mul x a b).trans_le (mul_le_of_le_one_left (limitNorm_nonneg _ _) (limitNorm_le_one _ _))).trans_lt h

theorem notMem_centre {a : T} : a ∉ centre x ↔ limitNorm x a = 1 := not_lt.trans (limitNorm_le_one x a).ge_iff_eq

instance : (centre x).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (notMem_centre.2 (limitNorm_one x)), fun {a b} => by
  contrapose!
  simp +contextual [notMem_centre, limitNorm_mul]⟩

theorem IsGeneric.tendsto_str (h : IsGeneric x) {s : MvPowerSeries (Fin O.e) O.W} {m}
    (hm : ∀ k, ‖O.W.subtype (s.coeff k)‖ ≤ ‖O.W.subtype (s.coeff m)‖) :
    Tendsto (fun j => ‖x j (O.str s)‖) atTop (𝓝 ‖O.W.subtype (s.coeff m)‖) := by
  have := B.complete
  obtain ⟨κ, hκ, e⟩ := h
  obtain ⟨k, h1, h2⟩ := hκ.tendsto_map _ O.norm_le s
  simpa only [e, (h1 m).antisymm (hm k)] using h2

def Over.Pt.Lies (x : O.Pt) (j : ℕ) : Prop := ∀ a, x (O.str a) = ev (a.map O.W.subtype) (xi B.toRoots Fin.val j)

theorem isGeneric_of_lies (h : ∀ j, (x j).Lies j) : IsGeneric x := ⟨_, isSteep_xi _ Fin.val_injective, h⟩

theorem exists_pt {x : T →+* C} {j : ℕ} (h : ∀ a, x (O.str a) = ev (a.map O.W.subtype) (xi B.toRoots Fin.val j)) :
    ∃ y : O.Pt, y.Lies j ∧ y.hom = x :=
  ⟨⟨x, by simp [h], fun s => ⟨j * (s + 1) + 1, by
    simpa [h, coord_xi] using congrArg (algebraMap _ C) (isPrimitiveRoot_ζ B.toRoots (j * (s + 1) + 1)).pow_eq_one⟩⟩, h, rfl⟩

variable (O) in
theorem exists_lies (j : ℕ) : ∃ x : O.Pt, x.Lies j := by
  have := B.complete
  have := B.algClosed
  obtain ⟨x, h⟩ := exists_extension O.str O.finite.to_isIntegral (evHom _ O.norm_le (xi B.toRoots Fin.val j))
    (((RingHom.injective_iff_ker_eq_bot _).1 O.injective).trans_le bot_le)
  exact (exists_pt h).imp fun _ h => h.1

variable (O) in
theorem exists_isGeneric : ∃ x : ℕ → O.Pt, IsGeneric x := (Classical.skolem.1 (exists_lies O)).imp fun _ => isGeneric_of_lies

instance : Nonempty O.Pt := (exists_lies O 0).nonempty

variable [IsDomain T]

variable (O) in
theorem exists_le_norm {a : T} (ha : a ≠ 0) : ∃ ε > 0, ∀ x : ℕ → O.Pt, IsGeneric x → ∀ᶠ j in atTop, ε ≤ ‖x j a‖ := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨s, s0, c, e⟩ : ∃ s ≠ 0, a ∣ O.str s :=
    let _ := O.str.toAlgebra
    have int : IsIntegral (MvPowerSeries (Fin O.e) O.W) a := O.finite.to_isIntegral a
    int.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  obtain ⟨m, hm⟩ := exists_max _ O.norm_le (s.coeff ·)
  obtain ⟨k, hk⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero s).1 s0
  obtain ⟨ε, h0, h1⟩ := exists_between (lt_of_lt_of_le (a := 0) (by simpa using hk) (hm k))
  refine ⟨ε, h0, fun x hx => ((hx.tendsto_str hm).eventually_const_le h1).mono fun j h => h.trans ?_⟩
  simpa [e] using mul_le_of_le_one_right (norm_nonneg (x j a)) ((x j).norm_le c)

variable [Fintype σ] {f : O.Pt → Chars p σ → B.F}

theorem exists_le_val (hf : f ∈ O.ring σ) (h : f ≠ 0) : ∃ ε > 0, ∀ x : ℕ → O.Pt, IsGeneric x → ε ≤ val x f := by
  obtain ⟨y, χ, h⟩ : ∃ y χ, f y χ ≠ 0 := by simpa [funext_iff] using h
  obtain ⟨α, _, a, ha⟩ := content hf
  obtain ⟨i, e⟩ := (ha y).1
  obtain ⟨ε, h0, k⟩ := exists_le_norm O (a := a i) fun z => h (by simpa [z] using (norm_le_gauss hf y χ).trans e.ge)
  exact ⟨ε, h0, fun x hx => (ge_of_tendsto (tendsto_limitNorm x _) (Nat.hyperfilter_le_atTop (k x hx))).trans ((val_spec ha x).2.2 ⟨i, rfl⟩)⟩

theorem IsGeneric.val_eq_zero (hx : IsGeneric x) (hf : f ∈ O.ring σ) : val x f = 0 ↔ f = 0 :=
  ⟨fun e => by_contra fun h => let ⟨_, h0, k⟩ := exists_le_val hf h; (h0.trans_le (k x hx)).ne' e,
    fun e => tendsto_nhds_unique (tendsto_val hf x) (by simp [e, gauss])⟩

instance : IsDomain (O.ring σ) :=
  have : NoZeroDivisors (O.ring σ) := ⟨fun {f g} h => by
    obtain ⟨x, hx⟩ := exists_isGeneric O
    have := (hx.val_eq_zero (mul_mem f.2 g.2)).2 (congrArg Subtype.val h)
    simpa [val_mul f.2 g.2, hx.val_eq_zero] using this⟩
  NoZeroDivisors.to_isDomain _

end ArtinSoluble.D.BoundaryPointRing
