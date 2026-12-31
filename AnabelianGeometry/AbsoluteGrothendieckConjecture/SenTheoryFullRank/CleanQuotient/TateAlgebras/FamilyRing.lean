import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TwistedTateRingLattice
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Substitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.PartialDerivatives
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

open Classical

def integralLattice₂ (p h : ℕ) [Fact p.Prime] : AddSubgroup (padicRationalSpace p h) where
  carrier := {a | ∀ i, ‖a i‖ ≤ 1}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    exact (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha i) (hb i))
  neg_mem' := by intro a ha i; simpa using ha i

variable {p : ℕ} [Fact p.Prime] {d f e e'' : ℕ}

section LinearFormCoefficients

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [CharZero Cp] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem family_rad_pos (i : Fin S.g) : 0 < S.rad i := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [W4Base.rad, Fin.cons_zero]
    exact norm_pos_iff.mpr S.baseElementNeZero
  · simp only [W4Base.rad, Fin.cons_succ]
    exact norm_pos_iff.mpr (S.vr'_ne l)

theorem lin_add_apply (a b : padicRationalSpace p S.h) (k : Fin S.g) :
    S.lin (a + b) k = S.lin a k + S.lin b k := by
  refine Fin.cases ?_ (fun l => ?_) k
  · simp only [W4Base.lin, Fin.cons_zero, W4Base.be, map_add, add_mul, Finset.sum_add_distrib]
  · simp only [W4Base.lin, Fin.cons_succ, map_add]

def linearCoeffHom (k : Fin S.g) : padicRationalSpace p S.h →+ Cp :=
  AddMonoidHom.mk' (fun a => S.lin a k) (fun a b => lin_add_apply S a b k)

theorem lin_zero_apply (k : Fin S.g) : S.lin 0 k = 0 := (linearCoeffHom S k).map_zero

theorem lin_neg_apply (a : padicRationalSpace p S.h) (k : Fin S.g) : S.lin (-a) k = -S.lin a k :=
  (linearCoeffHom S k).map_neg a

theorem mem_T_iff_rad_mul_norm_lin_lt (a : padicRationalSpace p S.h) :
    a ∈ S.T ↔ ∀ k, S.rad k * ‖S.lin a k‖ < expConvergenceRadius p := by
  change S.gnorm a < expConvergenceRadius p ↔ _
  unfold W4Base.gnorm
  constructor
  · intro h k
    exact (le_ciSup (Finite.bddAbove_range fun i => S.rad i * ‖S.lin a i‖) k).trans_lt h
  · intro h
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun i => S.rad i * ‖S.lin a i‖)
    rw [← hk]
    exact h k

theorem continuous_lin_apply (k : Fin S.g) : Continuous fun a : padicRationalSpace p S.h => S.lin a k := by
  refine Fin.cases ?_ (fun l => ?_) k
  · simp only [W4Base.lin, Fin.cons_zero, W4Base.be]
    exact continuous_finsetSum _ fun j _ => (S.c_cont j).mul continuous_const
  · simp only [W4Base.lin, Fin.cons_succ]
    exact S.up_cont l

theorem isOpen_T : IsOpen S.T := by
  have h : S.T = ⋂ k, {a | S.rad k * ‖S.lin a k‖ < expConvergenceRadius p} := by
    ext a
    rw [mem_T_iff_rad_mul_norm_lin_lt, Set.mem_iInter]
    rfl
  rw [h]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt (continuous_const.mul (continuous_lin_apply S k).norm) continuous_const

end LinearFormCoefficients

theorem ultrametric_norm_add_lt₂ {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {c : ℝ}
    (hx : ‖x‖ < c) (hy : ‖y‖ < c) : ‖x + y‖ < c :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem ultrametric_norm_sum_lt {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {κ : Type}
    (s : Finset κ) (g : κ → E) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖g i‖ < c) :
    ‖∑ i ∈ s, g i‖ < c := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, norm_zero]; exact hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ultrametric_norm_add_lt₂ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section TwistedCoefficientSum

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
  (D : twistedTateData p K) {T : Type} [CommRing T] (ψ : D.TwistedTateAmbientAlgebra →+* T)

theorem sum_map_co_one : ∑ a : D.ι, ψ ((1 : D.R).co D.expTwoCocycle a) = 1 := by
  rw [Finset.sum_eq_single 0]
  · rw [twistedGroupRing.co_one, if_pos rfl, map_one]
  · intro a _ ha
    rw [twistedGroupRing.co_one, if_neg ha, map_zero]
  · intro h
    exact absurd (Finset.mem_univ 0) h

theorem sum_map_co_zero : ∑ a : D.ι, ψ ((0 : D.R).co D.expTwoCocycle a) = 0 := by
  simp only [twistedGroupRing.co_zero, map_zero, Finset.sum_const_zero]

theorem sum_map_co_add (x y : D.R) :
    ∑ a : D.ι, ψ ((x + y).co D.expTwoCocycle a) =
      ∑ a : D.ι, ψ (x.co D.expTwoCocycle a) + ∑ a : D.ι, ψ (y.co D.expTwoCocycle a) := by
  simp only [twistedGroupRing.co_add, map_add, Finset.sum_add_distrib]

theorem sum_map_co_mul (hψ : ∀ a b, ψ (D.expTwoCocycle.c a b) = 1) (x y : D.R) :
    ∑ a : D.ι, ψ ((x * y).co D.expTwoCocycle a) =
      (∑ a : D.ι, ψ (x.co D.expTwoCocycle a)) * ∑ a : D.ι, ψ (y.co D.expTwoCocycle a) := by
  simp only [twistedGroupRing.co_mul, map_sum, map_mul, hψ, one_mul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun k => rfl)

end TwistedCoefficientSum

def expLatticeSubgroup {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [CharZero Cp] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : AddSubgroup (padicRationalSpace p S.h) where
  carrier := S.T
  zero_mem' := by
    show (0 : padicRationalSpace p S.h) ∈ S.T
    rw [mem_T_iff_rad_mul_norm_lin_lt]
    intro k
    rw [lin_zero_apply, norm_zero, mul_zero]
    exact tateAlgebras_lemma31 p
  add_mem' := by
    intro a b ha hb
    change a ∈ S.T at ha
    change b ∈ S.T at hb
    show a + b ∈ S.T
    rw [mem_T_iff_rad_mul_norm_lin_lt] at ha hb ⊢
    intro k
    rw [lin_add_apply]
    calc S.rad k * ‖S.lin a k + S.lin b k‖ ≤ S.rad k * max ‖S.lin a k‖ ‖S.lin b k‖ :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _)
            (family_rad_pos S k).le
      _ = max (S.rad k * ‖S.lin a k‖) (S.rad k * ‖S.lin b k‖) :=
          mul_max_of_nonneg _ _ (family_rad_pos S k).le
      _ < expConvergenceRadius p := max_lt (ha k) (hb k)
  neg_mem' := by
    intro a ha
    change a ∈ S.T at ha
    show -a ∈ S.T
    rw [mem_T_iff_rad_mul_norm_lin_lt] at ha ⊢
    intro k
    rw [lin_neg_apply, norm_neg]
    exact ha k

structure familyParameters (Q : hodgeTateQuotient p d f e e'') (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e Q.actB Q.cb Q.upB S) where
  n : ℕ
  η : ℝ
  hη : 0 < η
  cA : ℝ
  hcA : 0 ≤ cA
  norm_nu_le : ∀ t ∈ integralLattice₂ p (d + f + 1 + (e + e'')), ∀ i, ‖Q.nu i t‖ ≤ cA
  norm_upp_le : ∀ t ∈ integralLattice₂ p (d + f + 1 + (e + e'')), ∀ l, ‖Q.upp l t‖ ≤ cA
  small_s : (p : ℝ) ^ n * ‖S.vr‖ * (cA * η) < expConvergenceRadius p
  small_u : cA * η < expConvergenceRadius p
  hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))

variable {Q : hodgeTateQuotient p d f e e''} {F : completeAlgClosedFieldWithAction p} {S : W4Base p F.Cp F.G}
  {O : baseLyingOverHodgeTateDatum d e Q.actB Q.cb Q.upB S} (P : familyParameters Q F S O)

abbrev familyParameters.Λ (_P : familyParameters Q F S O) := integralLattice₂ p (d + f + 1 + (e + e''))

def familyParameters.bS : padicRationalSpace p (d + f + 1 + (e + e'')) →+ padicRationalSpace p S.h where
  toFun t := (((p : ℚ_[p]) ^ P.n)⁻¹) • (Q.q t ∘ Fin.cast O.hh)
  map_zero' := by
    funext i
    simp
  map_add' a b := by
    funext i
    simp [mul_add]

def familyParameters.ExpLatticePreimage : AddSubgroup P.Λ :=
  (expLatticeSubgroup S).comap (P.bS.comp (integralLattice₂ p (d + f + 1 + (e + e''))).subtype)

abbrev familyParameters.ι := P.Λ ⧸ P.ExpLatticePreimage

theorem familyParameters.ι_finite : Finite P.ι := by
  have hcpt : IsCompact ((integralLattice₂ p (d + f + 1 + (e + e'')) :
      Set (padicRationalSpace p (d + f + 1 + (e + e''))))) := by
    have h : ((integralLattice₂ p (d + f + 1 + (e + e'')) : Set (padicRationalSpace p (d + f + 1 + (e + e''))))) =
        Metric.closedBall 0 1 := by
      ext a
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      rfl
    rw [h]
    exact isCompact_closedBall 0 1
  have : CompactSpace P.Λ := isCompact_iff_compactSpace.mp hcpt
  have hq : Continuous Q.q := LinearMap.continuous_of_finiteDimensional _
  have hb : Continuous fun t : P.Λ => P.bS t.1 := by
    have : (fun t : P.Λ => P.bS t.1) = fun t : P.Λ =>
        (((p : ℚ_[p]) ^ P.n)⁻¹) • (Q.q t.1 ∘ Fin.cast O.hh) := rfl
    rw [this]
    have hf : Continuous fun t : P.Λ => (Q.q t.1 ∘ Fin.cast O.hh : Fin S.h → ℚ_[p]) :=
      continuous_pi fun i => (continuous_apply (Fin.cast O.hh i)).comp (hq.comp continuous_subtype_val)
    exact hf.const_smul (((p : ℚ_[p]) ^ P.n)⁻¹)
  have hopen : IsOpen (P.ExpLatticePreimage : Set P.Λ) := (isOpen_T S).preimage hb
  exact AddSubgroup.quotient_finite_of_isOpen P.ExpLatticePreimage hopen

instance : Fintype P.ι := @Fintype.ofFinite _ P.ι_finite

def familyParameters.rep (a : P.ι) : P.Λ := if a = 0 then 0 else Quotient.out a

theorem familyParameters.quotient_mk_rep (a : P.ι) : QuotientAddGroup.mk' P.ExpLatticePreimage (P.rep a) = a := by
  unfold familyParameters.rep
  split_ifs with h
  · rw [h, map_zero]
  · exact QuotientAddGroup.out_eq' a

abbrev familyParameters.σ (_P : familyParameters Q F S O) := Fin S.g ⊕ (Fin f ⊕ Fin e'')

def familyParameters.r : P.σ → ℝ := Sum.elim S.rad (fun _ => P.η)

theorem familyParameters.r_pos : ∀ i, 0 < P.r i := by
  intro i
  rcases i with k | k
  · exact family_rad_pos S k
  · exact P.hη

instance familyParameters.instPos : posPolyradius P.r := ⟨P.r_pos⟩

abbrev familyParameters.FamilyTateAlgebra := polyradiusTateAlgebra₂ F.Cp P.σ P.r

abbrev familyParameters.FirstTateVariable : P.FamilyTateAlgebra := polyradiusTateAlgebra₂.X (Sum.inl 0)

theorem familyParameters.familyTateAlgebra_norm_C (c : F.Cp) : ‖(polyradiusTateAlgebra₂.C c : P.FamilyTateAlgebra)‖ = ‖c‖ :=
  norm_algebraMap' P.FamilyTateAlgebra c

def familyParameters.yf (t : padicRationalSpace p (d + f + 1 + (e + e''))) : P.FamilyTateAlgebra :=
  ∑ k : Fin S.g, polyradiusTateAlgebra₂.C (S.lin (P.bS t) k) * polyradiusTateAlgebra₂.X (Sum.inl k) +
  ∑ i : Fin f, polyradiusTateAlgebra₂.C (((p : F.Cp) ^ P.n)⁻¹ * O.io (Q.nu i t)) * P.FirstTateVariable *
    polyradiusTateAlgebra₂.X (Sum.inr (Sum.inl i)) +
  ∑ l : Fin e'', polyradiusTateAlgebra₂.C (O.io (Q.upp l t)) * polyradiusTateAlgebra₂.X (Sum.inr (Sum.inr l))

def familyParameters.y : P.Λ →+ P.FamilyTateAlgebra where
  toFun t := P.yf t.1
  map_zero' := by
    simp [familyParameters.yf, lin_zero_apply]
  map_add' a b := by
    simp only [familyParameters.yf, AddMemClass.coe_add, map_add, lin_add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
    abel

theorem familyParameters.y_small (t : P.Λ) (ht : QuotientAddGroup.mk' P.ExpLatticePreimage t = 0) :
    mvPowerSeriesGaussNorm P.r (P.y t).val < expConvergenceRadius p := by
  have hT : P.bS t.1 ∈ S.T := (QuotientAddGroup.eq_zero_iff t).mp ht
  rw [mem_T_iff_rad_mul_norm_lin_lt] at hT
  change ‖P.yf t.1‖ < expConvergenceRadius p
  have hom := tateAlgebras_lemma31 p
  have hp : ‖((p : F.Cp) ^ P.n)⁻¹‖ = (p : ℝ) ^ P.n := by
    rw [norm_inv, norm_pow, S.norm_p, inv_pow, inv_inv]
  have hX : ∀ i : P.σ, ‖(polyradiusTateAlgebra₂.X i : P.FamilyTateAlgebra)‖ = P.r i := fun i => polyradiusTateAlgebra₂.norm_X i
  have hr0 : P.r (Sum.inl 0) = ‖S.vr‖ := by
    simp only [familyParameters.r, Sum.elim_inl, W4Base.rad, Fin.cons_zero]
  unfold familyParameters.yf
  refine ultrametric_norm_add_lt₂ (ultrametric_norm_add_lt₂ ?_ ?_) ?_
  · refine ultrametric_norm_sum_lt _ _ hom fun k _ => ?_
    calc _ ≤ ‖(polyradiusTateAlgebra₂.C (S.lin (P.bS t.1) k) : P.FamilyTateAlgebra)‖ * ‖(polyradiusTateAlgebra₂.X (Sum.inl k) : P.FamilyTateAlgebra)‖ :=
          norm_mul_le _ _
      _ = S.rad k * ‖S.lin (P.bS t.1) k‖ := by
          rw [familyParameters.familyTateAlgebra_norm_C, hX, mul_comm]
          rfl
      _ < expConvergenceRadius p := hT k
  · refine ultrametric_norm_sum_lt _ _ hom fun i _ => ?_
    have hν : ‖Q.nu i t.1‖ ≤ P.cA := P.norm_nu_le t.1 t.2 i
    have h1 : 0 ≤ (p : ℝ) ^ P.n * ‖S.vr‖ * P.η :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (norm_nonneg _)) P.hη.le
    calc _ ≤ ‖(polyradiusTateAlgebra₂.C (((p : F.Cp) ^ P.n)⁻¹ * O.io (Q.nu i t.1)) : P.FamilyTateAlgebra)‖ *
          ‖(polyradiusTateAlgebra₂.X (Sum.inl 0) : P.FamilyTateAlgebra)‖ * ‖(polyradiusTateAlgebra₂.X (Sum.inr (Sum.inl i)) : P.FamilyTateAlgebra)‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (p : ℝ) ^ P.n * ‖Q.nu i t.1‖ * ‖S.vr‖ * P.η := by
          rw [familyParameters.familyTateAlgebra_norm_C, norm_mul, hp, O.io_norm, hX, hX, hr0]
          rfl
      _ = ((p : ℝ) ^ P.n * ‖S.vr‖ * P.η) * ‖Q.nu i t.1‖ := by ring
      _ ≤ ((p : ℝ) ^ P.n * ‖S.vr‖ * P.η) * P.cA := mul_le_mul_of_nonneg_left hν h1
      _ = (p : ℝ) ^ P.n * ‖S.vr‖ * (P.cA * P.η) := by ring
      _ < expConvergenceRadius p := P.small_s
  · refine ultrametric_norm_sum_lt _ _ hom fun l _ => ?_
    have hu : ‖Q.upp l t.1‖ ≤ P.cA := P.norm_upp_le t.1 t.2 l
    calc _ ≤ ‖(polyradiusTateAlgebra₂.C (O.io (Q.upp l t.1)) : P.FamilyTateAlgebra)‖ *
          ‖(polyradiusTateAlgebra₂.X (Sum.inr (Sum.inr l)) : P.FamilyTateAlgebra)‖ := norm_mul_le _ _
      _ = ‖Q.upp l t.1‖ * P.η := by
          rw [familyParameters.familyTateAlgebra_norm_C, O.io_norm, hX]
          rfl
      _ ≤ P.cA * P.η := mul_le_mul_of_nonneg_right hu P.hη.le
      _ < expConvergenceRadius p := P.small_u

def familyParameters.D : twistedTateData p F.Cp where
  norm_p := S.norm_p
  Λ := P.Λ
  ι := P.ι
  pr := QuotientAddGroup.mk' P.ExpLatticePreimage
  rep := P.rep
  projRep := P.quotient_mk_rep
  rep_zero := by simp [familyParameters.rep]
  σ := P.σ
  r := P.r
  r_pos := P.r_pos
  y := P.y
  y_small := P.y_small

abbrev familyParameters.X := P.D.R

def familyParameters.β : P.Λ →+ P.FamilyTateAlgebra where
  toFun t := polyradiusTateAlgebra₂.C ((p : F.Cp) ^ P.n * S.be (P.bS t.1)) +
    ∑ i : Fin f, polyradiusTateAlgebra₂.C (O.io (Q.nu i t.1)) * polyradiusTateAlgebra₂.X (Sum.inr (Sum.inl i))
  map_zero' := by
    simp [W4Base.be]
  map_add' a b := by
    simp only [W4Base.be, AddMemClass.coe_add, map_add, add_mul, mul_add,
      Finset.sum_add_distrib]
    abel

theorem base_rad_pos {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [CharZero Cp] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : ∀ i, 0 < S.rad i := by
  exact family_rad_pos S

instance posPolyradius_rad {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [CharZero Cp] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : posPolyradius S.rad := ⟨base_rad_pos S⟩

instance familyParameters.instPosη : posPolyradius (fun _ : Fin f => P.η) := ⟨fun _ => P.hη⟩

def familyParameters.kε : P.FamilyTateAlgebra →+* polyradiusTateAlgebra₂ F.Cp (Fin f) (fun _ => P.η) :=
  polyradiusTateAlgebra₂.subst (RingHom.id F.Cp) (fun _ => rfl)
    (Sum.elim (fun _ => 0) (Sum.elim (fun i => polyradiusTateAlgebra₂.X i) (fun _ => 0))) (by
      intro i
      rcases i with k | k | k
      · show ‖(0 : polyradiusTateAlgebra₂ F.Cp (Fin f) fun _ => P.η)‖ ≤ P.r (Sum.inl k)
        rw [norm_zero]
        exact (P.r_pos _).le
      · show ‖(polyradiusTateAlgebra₂.X k : polyradiusTateAlgebra₂ F.Cp (Fin f) fun _ => P.η)‖ ≤ P.η
        rw [polyradiusTateAlgebra₂.norm_X]
      · show ‖(0 : polyradiusTateAlgebra₂ F.Cp (Fin f) fun _ => P.η)‖ ≤ P.η
        rw [norm_zero]
        exact P.hη.le)

theorem familyParameters.kε_C (c : F.Cp) : P.kε (polyradiusTateAlgebra₂.C c) = polyradiusTateAlgebra₂.C c :=
  polyradiusTateAlgebra₂.subst_C _ _ _ _ c

theorem familyParameters.kε_X (i : P.σ) : P.kε (polyradiusTateAlgebra₂.X i) =
    Sum.elim (fun _ => 0) (Sum.elim (fun i => polyradiusTateAlgebra₂.X i) (fun _ => 0)) i :=
  polyradiusTateAlgebra₂.subst_X _ _ _ _ i

theorem familyParameters.kε_smul (c : F.Cp) (x : P.FamilyTateAlgebra) : P.kε (c • x) = c • P.kε x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, polyradiusTateAlgebra₂.algebraMap_eq, polyradiusTateAlgebra₂.algebraMap_eq,
    P.kε_C]

theorem familyParameters.kε_y (t : P.Λ) : P.kε (P.y t) = 0 := by
  change P.kε (P.yf t.1) = 0
  unfold familyParameters.yf
  simp only [map_add, map_sum, map_mul, P.kε_C, P.kε_X, familyParameters.FirstTateVariable, Sum.elim_inl,
    Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem familyParameters.kEpsilon_bexp_of_mk_eq_zero (t : P.Λ) (ht : QuotientAddGroup.mk' P.ExpLatticePreimage t = 0) :
    P.kε (tateAlgebrasDef1 (K := F.Cp) (P.y t)) = 1 := by
  rw [tateAlgebras_lemma4 p S.norm_p P.kε P.kε_smul (fun x => polyradiusTateAlgebra₂.subst_norm _ _ _ _ x)
    (P.y t) (P.y_small t ht), P.kε_y, tateAlgebras_lemma11 p S.norm_p]

theorem familyParameters.valHom_kEpsilon_coc_eq_one (a b : P.D.ι) :
    (polyradiusTateAlgebra₂.valHom.comp P.kε) (P.D.expTwoCocycle.c a b) = 1 := by
  change polyradiusTateAlgebra₂.valHom (P.kε (tateAlgebrasDef1 (K := F.Cp) (P.y (P.D.dl a b)))) = 1
  rw [P.kEpsilon_bexp_of_mk_eq_zero _ (P.D.pr_dl_eq_zero a b), map_one]

def familyParameters.zeroSectionFun (x : P.X) : MvPowerSeries (Fin f) F.Cp :=
  ∑ a : P.ι, (P.kε (x.co P.D.expTwoCocycle a)).val

theorem familyParameters.zeroSectionFun_one : P.zeroSectionFun 1 = 1 := by
  exact sum_map_co_one P.D (polyradiusTateAlgebra₂.valHom.comp P.kε)

theorem familyParameters.zeroSectionFun_mul (x y : P.X) : P.zeroSectionFun (x * y) = P.zeroSectionFun x * P.zeroSectionFun y := by
  exact sum_map_co_mul P.D (polyradiusTateAlgebra₂.valHom.comp P.kε) P.valHom_kEpsilon_coc_eq_one x y

theorem familyParameters.zeroSectionFun_add (x y : P.X) : P.zeroSectionFun (x + y) = P.zeroSectionFun x + P.zeroSectionFun y := by
  exact sum_map_co_add P.D (polyradiusTateAlgebra₂.valHom.comp P.kε) x y

theorem familyParameters.zeroSectionFun_zero : P.zeroSectionFun 0 = 0 := by
  exact sum_map_co_zero P.D (polyradiusTateAlgebra₂.valHom.comp P.kε)

def familyParameters.sec : P.X →+* MvPowerSeries (Fin f) F.Cp where
  toFun := P.zeroSectionFun
  map_one' := P.zeroSectionFun_one
  map_mul' := P.zeroSectionFun_mul
  map_zero' := P.zeroSectionFun_zero
  map_add' := P.zeroSectionFun_add

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
