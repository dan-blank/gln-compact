import ForMathlib.NumberTheory.Buildings.Orthogonal

open Module
open scoped Pointwise

namespace Science.Buildings

section Field

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {ι κ : Type*}

theorem Lattice.ext {L L' : Lattice R K V} (h : ∀ v, v ∈ L.1 ↔ v ∈ L'.1) : L = L' :=
  Subtype.ext (Submodule.ext h)

theorem Lattice.toClass_eq_iff {L L' : Lattice R K V} :
    L.toClass = L'.toClass ↔ ∃ a : Kˣ, a • L' = L :=
  Quotient.eq''

@[simp] theorem Lattice.toClass_units_smul (a : Kˣ) (L : Lattice R K V) :
    (a • L).toClass = L.toClass :=
  toClass_eq_iff.2 ⟨a, rfl⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

theorem Lattice.ofBasis_basis (L : Lattice R K V) : ofBasis R L.basis = L := Subtype.ext <| by
  have : ⇑L.basis = L.1.subtype ∘ Module.Free.chooseBasis R L.1 := funext fun i => by simp [basis]
  change Submodule.span _ _ = _
  rw [this, Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]

variable (R K) in
theorem isUltrametricDist_normedField : letI := normedField R K; IsUltrametricDist K :=
  letI := normedField R K
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (IsDedekindDomain.HeightOneSpectrum.isNonarchimedean_adicAbv _ _)

variable (R K) in
theorem integers_normedField : letI := normedField R K
    haveI := isUltrametricDist_normedField R K
    Fact ((NormedField.valuation (K := K)).Integers R) :=
  letI := normedField R K
  haveI := isUltrametricDist_normedField R K
  ⟨IsFractionRing.injective R K,
    fun r => IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_le_one (K := K) _ one_lt_two r,
    fun _ hc => IsDiscreteValuationRing.exists_lift_of_le_one
      ((WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 hc)⟩

end Field

variable {R K V : Type*} [CommRing R] [IsDomain R] [NormedField K] [IsUltrametricDist K]
  [Algebra R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [hR : Fact ((NormedField.valuation (K := K)).Integers R)] {ι κ : Type*}

omit [IsDomain R] in
theorem norm_le_one_iff {c : K} : ‖c‖ ≤ 1 ↔ c ∈ Set.range (algebraMap R K) :=
  ⟨fun h => hR.out.exists_of_le_one h, fun ⟨r, h⟩ => h ▸ hR.out.map_le_one r⟩

variable [IsFractionRing R K]

theorem Lattice.mem_ofBasis [Finite ι] {b : Basis ι K V} {v : V} :
    v ∈ (ofBasis R b).1 ↔ ∀ i, ‖b.repr v i‖ ≤ 1 :=
  (b.mem_span_iff_repr_mem R v).trans (forall_congr' fun _ => norm_le_one_iff.symm)

variable [IsDiscreteValuationRing R]

theorem generates_of_irreducible {π : R} (hπ : Irreducible π) : Generates (algebraMap R K π) where
  ne_zero := by simpa using hπ.ne_zero
  lt_one := hR.out.valuation_irreducible_lt_one hπ
  exists_zpow a ha := by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ ha
    have : ‖algebraMap R K u‖ = 1 := congrArg NNReal.toReal (hR.out.valuation_unit u)
    exact ⟨m, by rw [Units.smul_def, Algebra.smul_def, norm_mul, this, one_mul, norm_zpow]⟩

namespace Lattice

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] hR in
private theorem exists_ofBasis_eq [Finite ι] (b : Basis ι K V) {v : V} (hv : v ≠ 0) :
    ∃ c : Kˣ, UltraNorm.ofBasis b 1 (fun _ => one_pos) v = ‖(c : K)‖ := by
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => hv (b.ext_elem fun i => isEmptyElim i)
  obtain ⟨i, hi⟩ := (UltraNorm.isOrthogonal_ofBasis b 1 fun _ => one_pos).exists_eq v
  exact ⟨Units.mk0 (b.repr v i) fun h0 => (UltraNorm.pos _ hv).ne' (by simpa [h0] using hi),
    by simpa using hi⟩

theorem mem_iff_gauge {L : Lattice R K V} {v : V} : v ∈ L.1 ↔ L.gauge v ≤ 1 := by
  conv_lhs => rw [← L.ofBasis_basis]
  simp [gauge, mem_ofBasis, (UltraNorm.isOrthogonal_ofBasis _ _ _).le_iff zero_le_one]

omit hR in
theorem exists_gauge_eq (L : Lattice R K V) {v : V} (hv : v ≠ 0) :
    ∃ c : Kˣ, L.gauge v = ‖(c : K)‖ := by
  rw [gauge]
  exact exists_ofBasis_eq _ hv

omit [IsUltrametricDist K] in
private theorem le_of_ball {x y : UltraNorm K V} (hx : ∀ v ≠ 0, ∃ c : Kˣ, x v = ‖(c : K)‖)
    (h : ∀ v, x v ≤ 1 → y v ≤ 1) (v : V) : y v ≤ x v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨c, hc⟩ := hx v hv
  have := h ((c : K)⁻¹ • v) (by simp [x.map_smul, hc])
  rwa [y.map_smul, norm_inv, inv_mul_le_iff₀ (by simp), mul_one, ← hc] at this

private theorem gauge_eq {L : Lattice R K V} {x : UltraNorm K V}
    (hx : ∀ v ≠ 0, ∃ c : Kˣ, x v = ‖(c : K)‖) (h : ∀ v, v ∈ L.1 ↔ x v ≤ 1) : L.gauge = x :=
  UltraNorm.ext fun v => le_antisymm
    (le_of_ball hx (fun _ hv => mem_iff_gauge.1 ((h _).2 hv)) v)
    (le_of_ball (fun _ => L.exists_gauge_eq) (fun _ hv => (h _).1 (mem_iff_gauge.2 hv)) v)

private theorem gauge_ofBasis [Finite ι] (b : Basis ι K V) :
    (ofBasis R b).gauge = UltraNorm.ofBasis b 1 fun _ => one_pos :=
  gauge_eq (fun _ => exists_ofBasis_eq b) fun v => by
    simp [mem_ofBasis, (UltraNorm.isOrthogonal_ofBasis _ _ _).le_iff zero_le_one]

@[simp] theorem gauge_ofBasis_basis [Finite ι] (b : Basis ι K V) (i : ι) :
    (ofBasis R b).gauge (b i) = 1 := by
  simp [gauge_ofBasis]

end Lattice

end Science.Buildings
