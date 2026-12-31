import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.OpenCell
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ComplexMeasures
section
open Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] {n : ℕ}
def Blk (l : ℕ) (h : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, (l ≤ i ∨ l ≤ j) → h i j = (1 : Matrix (Fin n) (Fin n) R) i j
def columnElementaryGL (c : Fin n → R) (q : Fin n) : GL (Fin n) R := toGL (1 + vecMulVec c (Pi.single q 1))
theorem det_one_add_vecMulVec (c d : Fin n → R) : (1 + vecMulVec c d).det = 1 + d ⬝ᵥ c := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
theorem columnElementaryGL_val {c : Fin n → R} {q : Fin n} (h : c q = 0) : (columnElementaryGL c q).val = 1 + vecMulVec c (Pi.single q 1) :=
  toGL_val ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_one_add_vecMulVec]; simp [h]))
theorem columnElementaryGL_unitriangular {c : Fin n → R} {q : Fin n} (h : ∀ i, q ≤ i → c i = 0) : UniT (columnElementaryGL c q) := fun i j hij => by
  rw [columnElementaryGL_val (h q le_rfl), Matrix.add_apply, vecMulVec_apply]
  by_cases e : j = q
  · rw [h i (e ▸ hij)]; simp
  · simp [e]
theorem superdiagonal_columnElementaryGL {c : Fin n → R} {p q : Fin n} (hq : (q : ℕ) = p + 1) (h : c q = 0) : supA (columnElementaryGL c q).val = c p := by
  rw [columnElementaryGL_val h, superdiagonalSum_fin, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · have : p ≠ q := fun e => by rw [e] at hq; omega
    simp [hq, vecMulVec_apply, this]
  · intro j _ hj; rw [if_neg fun e => hj (Fin.ext (e.trans hq.symm))]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with e
    · have h1 : i ≠ j := fun e' => by rw [e'] at e; omega
      have h2 : j ≠ q := fun e' => hi (Fin.ext (by rw [e'] at e; omega))
      simp [vecMulVec_apply, h1, h2]
    · rfl
  · simp
def trunc (p : Fin n) (y : Fin n → R) : Fin n → R := fun j => if j ≤ p then y j else 0
theorem exists_unitriangular_conj_elementary {h : GL (Fin n) R} {p q : Fin n} (hq : (q : ℕ) = p + 1) (hh : Blk (p + 1) h.val) (y : Fin n → R) :
    ∃ u, UniT u ∧ supA u.val = h.val p ⬝ᵥ y ∧ h * columnElementaryGL (trunc p y) q = u * h := by
  have hc : ∀ i, q ≤ i → (h.val *ᵥ trunc p y) i = 0 := fun i hi => by
    have hi' : (q : ℕ) ≤ i := hi
    show ∑ j, h.val i j * trunc p y j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : j ≤ p
    · have e' : (j : ℕ) ≤ p := e
      rw [hh i j (Or.inl (by omega)), Matrix.one_apply_ne (fun e'' => by rw [e''] at hi'; omega), zero_mul]
    · simp [trunc, e]
  have hqp : ¬ q ≤ p := fun e => by have : (q : ℕ) ≤ p := e; omega
  refine ⟨columnElementaryGL (h.val *ᵥ trunc p y) q, columnElementaryGL_unitriangular hc, ?_, Units.ext ?_⟩
  · rw [superdiagonal_columnElementaryGL hq (hc q le_rfl)]
    show ∑ j, h.val p j * trunc p y j = ∑ j, h.val p j * y j
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : j ≤ p
    · simp [trunc, e]
    · have e' : (p : ℕ) < j := not_le.1 e
      rw [hh p j (Or.inr e'), Matrix.one_apply_ne (fun e'' => by rw [e''] at e'; omega)]; simp
  · rw [Units.val_mul, Units.val_mul, columnElementaryGL_val (hc q le_rfl), columnElementaryGL_val (by simp [trunc, hqp]), Matrix.mul_add,
      Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, Matrix.mul_one, Matrix.one_mul]
    congr 2
    funext j
    rw [single_one_vecMul, Matrix.row_apply, hh q j (Or.inl hq.ge), Matrix.one_apply, Pi.single_apply]
    simp [eq_comm]
def gam (p : Fin n) (θ : Fin n → R) : GL (Fin n) R := toGL (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1))
theorem gam_unit {p : Fin n} {θ : Fin n → R} (h : IsUnit (θ p)) :
    IsUnit (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1) : Matrix (Fin n) (Fin n) R) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_one_add_vecMulVec]; simpa using h)
theorem gam_one (p : Fin n) : gam p (Pi.single p (1 : R)) = 1 := by
  rw [gam, sub_self, vecMulVec_zero, add_zero, ← Units.val_one, toGL_coe]
theorem gam_mat_cont (p : Fin n) : Continuous fun θ : Fin n → R =>
    (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1) : Matrix (Fin n) (Fin n) R) :=
  continuous_const.add (continuous_const.matrix_vecMulVec (continuous_id.sub continuous_const))
theorem gam_contAt {p : Fin n} {θ : Fin n → R} (h : IsUnit (θ p)) : ContinuousAt (gam p) θ :=
  ContinuousAt.comp (f := fun θ : Fin n → R => (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1) :
    Matrix (Fin n) (Fin n) R)) (toGL_contAt (gam_unit h)) (gam_mat_cont p).continuousAt
theorem toGL_meas [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → Matrix (Fin n) (Fin n) R} (hf : Continuous f) :
    Measurable fun x => toGL (f x) := by
  classical
  have := ContinuousOn.measurable_piecewise (s := {x | IsUnit (f x)}) (f := fun x => toGL (f x)) (g := fun _ => 1)
    (fun x hx => ((toGL_contAt hx).comp hf.continuousAt).continuousWithinAt) continuousOn_const
    (unit_open.preimage hf).measurableSet
  convert this using 2 with x
  by_cases h : IsUnit (f x) <;> simp [Set.piecewise, h, toGL_not]
theorem dec {h : GL (Fin n) R} {p : Fin n} (hh : Blk (p + 1) h.val) (hu : IsUnit (h.val p p)) :
    ∃ u h' : GL (Fin n) R, UniT u ∧ Blk p h'.val ∧ h = u * h' * gam p (h.val p) := by
  obtain ⟨t, ht⟩ := hu
  let c : Fin n → R := fun i => if i < p then h.val i p * (t⁻¹).val else 0
  let M : Matrix (Fin n) (Fin n) R := of fun i j => if i = p then Pi.single (M := fun _ => R) p 1 j else h.val i j - c i * h.val p j
  have hc : ∀ i, p ≤ i → c i = 0 := fun i hi => if_neg (not_lt.2 hi)
  have hM : Blk p M := fun i j hij => by
    by_cases e : i = p
    · subst e; simp [M, Matrix.one_apply, Pi.single_apply, eq_comm]
    simp only [M, of_apply, if_neg e]
    rcases lt_or_gt_of_ne e with l | l
    · have l' : (i : ℕ) < p := l
      have hj : (p : ℕ) ≤ j := by omega
      rcases eq_or_lt_of_le hj with e' | e'
      · obtain rfl : p = j := Fin.ext e'
        simp [c, l, ← ht, mul_assoc, Matrix.one_apply_ne e]
      · rw [hh i j (Or.inr e'), hh p j (Or.inr e'), Matrix.one_apply_ne (i := p) (fun e'' => by rw [e''] at e'; omega)]
        simp
    · rw [hc i l.le, hh i j (Or.inl l)]; simp
  have hMp : M *ᵥ Pi.single p 1 = Pi.single p 1 := by
    funext i
    rw [mulVec_single_one, Matrix.col_apply, hM i p (Or.inr le_rfl), Matrix.one_apply, Pi.single_apply]
  have key : (columnElementaryGL c p).val * M * (gam p (h.val p)).val = h.val := by
    rw [gam, toGL_val (gam_unit ⟨t, ht⟩), columnElementaryGL_val (hc p le_rfl), Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one,
      mul_vecMulVec, hMp, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, single_one_vecMul]
    ext i j
    by_cases e : i = p
    · subst e; simp [M, vecMulVec_apply, hc i le_rfl]
    · simp [M, vecMulVec_apply, e]
  refine ⟨columnElementaryGL c p, (columnElementaryGL c p)⁻¹ * h * (gam p (h.val p))⁻¹, columnElementaryGL_unitriangular hc, ?_, by group⟩
  have : ((columnElementaryGL c p)⁻¹ * h * (gam p (h.val p))⁻¹).val = M := by
    rw [Units.val_mul, Units.val_mul]
    conv_lhs => enter [1, 2]; rw [← key]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
  rwa [this]
section
variable {A : Type} [CommRing A]
def sc (n : ℕ) (ε : Aˣ) : GL (Fin n) A := dg fun _ => ε
abbrev Zs (A : Type) [CommRing A] := rootsOfUnity 2 A
end
end SymplecticTransfer.E5
end
end
section
open Matrix Filter Topology MeasureTheory BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R] {n : ℕ}
structure Chr (R : Type) [NormedCommRing R] where
  f : R → ℂ
  add : ∀ s t, f (s + t) = f s * f t
  norm : ∀ t, ‖f t‖ = 1
  cont : Continuous f
  nd : ∀ t ≠ 0, ∃ y, f (t * y) ≠ 1
  hf : R
  two : hf * 2 = 1
variable (ψ : Chr R)
theorem Chr.ne (t : R) : ψ.f t ≠ 0 := norm_ne_zero_iff.1 (by rw [ψ.norm]; exact one_ne_zero)
theorem Chr.zero : ψ.f 0 = 1 := mul_left_cancel₀ (ψ.ne 0) (by rw [← ψ.add]; simp)
theorem Chr.neg (t : R) : ψ.f (-t) = (ψ.f t)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← ψ.add]; simp [ψ.zero])
def Chr.ch {κ : Type} [Fintype κ] (y : κ → R) : (κ → R) →ᵇ ℂ :=
  ofNormedAddCommGroup (fun θ => (ψ.f (θ ⬝ᵥ y))⁻¹)
    ((ψ.cont.comp (continuous_id.dotProduct continuous_const)).inv₀ fun _ => ψ.ne _) 1 fun θ => by simp [ψ.norm]
theorem refine_ψ {X κ : Type} [Fintype κ] {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    (h𝒜 : 𝒜 ≤ mX) {a : X → ℂ} (ha : Integrable a μ) {θ : X → κ → R} (hθ : Measurable θ)
    (h : ∀ y, Van 𝒜 μ fun x => a x * (ψ.f (θ x ⬝ᵥ y))⁻¹) :
    Van (𝒜 ⊔ MeasurableSpace.comap θ inferInstance) μ a := by
  classical
  refine vanishing_sup_comap_of_characters h𝒜 ha hθ ψ.ch (by ext θ; simp [Chr.ch, ψ.zero]) (fun s t => ?_) (fun t => ?_) (fun x x' hx => ?_) h
  · ext θ; simp [Chr.ch, ψ.add, mul_comm]
  · ext θ; simp [Chr.ch, ψ.neg]; rw [← Complex.inv_eq_conj (ψ.norm _), inv_inv]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    obtain ⟨y, hy⟩ := ψ.nd _ (sub_ne_zero.2 hi)
    refine ⟨Pi.single i y, fun e => hy ?_⟩
    simp only [Chr.ch, coe_ofNormedAddCommGroup, dotProduct_single, _root_.inv_inj] at e
    rw [sub_mul, sub_eq_add_neg, ψ.add, ψ.neg, e, mul_inv_cancel₀ (ψ.ne _)]
theorem Van.shrink {X : Type} {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} (h𝒜 : 𝒜 ≤ mX)
    {a : X → ℂ} {O O' : Set X} (h : Van 𝒜 (μ.restrict O) a) (hO : MeasurableSet[𝒜] O') :
    Van 𝒜 (μ.restrict (O' ∩ O)) a := fun E hE => by
  rw [← Measure.restrict_restrict (h𝒜 _ hO), Measure.restrict_restrict (h𝒜 _ hE)]
  exact h _ (hE.inter hO)
theorem Van.congr {X : Type} {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    {a a' : X → ℂ} {O : Set X} (h : Van 𝒜 (μ.restrict O) a) (hO : MeasurableSet O) (e : ∀ x ∈ O, a x = a' x) :
    Van 𝒜 (μ.restrict O) a' := fun E hE => by
  rw [← h E hE]
  exact integral_congr_ae (ae_restrict_of_ae ((ae_restrict_mem hO).mono fun x hx => (e x hx).symm))
structure SubSigmaAlgebra (X : Type) [mX : MeasurableSpace X] where
  m : MeasurableSpace X
  le : m ≤ mX
def SubSigmaAlgebra.adj {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (𝒜 : SubSigmaAlgebra X) {θ : X → Y} (h : Measurable θ) : SubSigmaAlgebra X :=
  ⟨𝒜.m ⊔ MeasurableSpace.comap θ inferInstance, sup_le 𝒜.le h.comap_le⟩
theorem SubSigmaAlgebra.adj_new {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (𝒜 : SubSigmaAlgebra X) {θ : X → Y} (h : Measurable θ) :
    Measurable[(𝒜.adj h).m] θ := (comap_measurable θ).mono le_sup_right le_rfl
theorem SubSigmaAlgebra.measurable_adj_of_measurable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (𝒜 : SubSigmaAlgebra X) {θ : X → Y}
    (h : Measurable θ) {s : X → Z} (hs : Measurable[𝒜.m] s) : Measurable[(𝒜.adj h).m] s := hs.mono le_sup_left le_rfl
structure IsBoundedWhittaker (W : Sp n R → ℂ) : Prop where
  cont : Continuous W
  bd : ∃ C, ∀ g, ‖W g‖ ≤ C
  m : ∀ u g, UniT u → W (mS u * g) = (ψ.f (supA u.val))⁻¹ * W g
  n : ∀ b g, W (nS b * g) = (ψ.f ((eA n R ᵥ* b.1) ⬝ᵥ eA n R * ψ.hf))⁻¹ * W g
variable {ψ} {W : Sp n R → ℂ} {μ : Measure (Sp n R)} {ι : Type} {a : ι → Sp n R → ℂ}
theorem IsBoundedWhittaker.int (hW : IsBoundedWhittaker ψ W) {a : Sp n R → ℂ} (ha : Integrable a μ) (g) : Integrable (fun x => a x * W (x * g)) μ :=
  let ⟨_, hC⟩ := hW.bd
  int_bdd ha (hW.cont.comp (continuous_mul_const g)).aestronglyMeasurable fun _ => hC _
theorem step (hW : IsBoundedWhittaker ψ W) (𝒜 : SubSigmaAlgebra (Sp n R)) {a : Sp n R → ℂ} {O : Set (Sp n R)}
    (hO : MeasurableSet O) (ha : Integrable a μ) (h : ∀ g, Van 𝒜.m (μ.restrict O) fun x => a x * W (x * g))
    {κ : Type} [Fintype κ] {θ : Sp n R → κ → R} (hθ : Measurable θ) (δ : (κ → R) → Sp n R → Sp n R)
    (hδ : ∀ y, Measurable[𝒜.m] (δ y))
    (e : ∀ y g, ∀ x ∈ O, W (x * δ y x * g) = (ψ.f (θ x ⬝ᵥ y))⁻¹ * W (x * g)) (g) :
    Van (𝒜.adj hθ).m (μ.restrict O) fun x => a x * W (x * g) := by
  obtain ⟨C, hC⟩ := hW.bd
  refine refine_ψ ψ 𝒜.le (hW.int ha g).restrict hθ fun y => ?_
  have := upgrade 𝒜.le (μ := μ.restrict O) (K := fun x t => a x * W (x * t)) (ha.norm.mul_const C).restrict
    (fun x t => by rw [norm_mul]; gcongr; exact hC _)
    (fun x => continuous_const.mul (hW.cont.comp (continuous_const_mul x))) (fun t => (hW.int ha t).restrict.1) h
    (γ := fun x => δ y x * g) ((measurable_mul_const g).comp (hδ y))
  refine this.congr hO fun x hx => ?_
  rw [← mul_assoc, e y g x hx]; ring
variable (W μ a) in
def Inv (l : ℕ) : Prop := ∃ (𝒜 : SubSigmaAlgebra (Sp n R)) (O : Set (Sp n R)) (s : Sp n R → Sp n R),
  MeasurableSet O ∧ O ∈ 𝓝 (wSp n R) ∧ Measurable[𝒜.m] s ∧ ContinuousAt s (wSp n R) ∧
  s (wSp n R) = wSp n R ∧ (∀ i g, Van 𝒜.m (μ.restrict O) fun x => a i x * W (x * g)) ∧
  ∀ x ∈ O, ∃ (b : Sym n R) (u h : GL (Fin n) R) (ε : Rˣ), UniT u ∧ ε * ε = 1 ∧ Blk l h.val ∧
    x = nS b * mS (u * sc n ε * h) * s x
theorem sec_meas {X : Type} [MeasurableSpace X] {θ : X → Fin n → R} {s : X → Sp n R} (p : Fin n)
    (hθ : Measurable θ) (hs : Measurable s) : Measurable fun x => mS (gam p (θ x)) * s x :=
  (continuous_siegelLevi₂.measurable.comp ((toGL_meas (gam_mat_cont p)).comp hθ)).mul hs
theorem conj_meas {X : Type} [MeasurableSpace X] {s : X → Sp n R} (t : Sp n R)
    (hs : Measurable s) : Measurable fun x => (s x)⁻¹ * t * s x := (hs.inv.mul_const t).mul hs
theorem SubSigmaAlgebra.sec (𝒜 : SubSigmaAlgebra (Sp n R)) {θ : Sp n R → Fin n → R} {s : Sp n R → Sp n R} (p : Fin n)
    (hθ : Measurable[𝒜.m] θ) (hs : Measurable[𝒜.m] s) : Measurable[𝒜.m] fun x => mS (gam p (θ x)) * s x :=
  @sec_meas R _ _ _ _ _ n _ 𝒜.m _ _ p hθ hs
theorem SubSigmaAlgebra.conj (𝒜 : SubSigmaAlgebra (Sp n R)) {s : Sp n R → Sp n R} (t : Sp n R)
    (hs : Measurable[𝒜.m] s) : Measurable[𝒜.m] fun x => (s x)⁻¹ * t * s x :=
  @conj_meas R _ _ _ _ _ n _ 𝒜.m _ t hs
theorem SubSigmaAlgebra.comp {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (𝒜 : SubSigmaAlgebra X) {θ : X → Y}
    {f : Y → Z} (hf : Measurable f) (h : Measurable[𝒜.m] θ) : Measurable[𝒜.m] fun x => f (θ x) := hf.comp h
end SymplecticTransfer.E5
end
end
section
open Matrix Filter Topology MeasureTheory BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R] {n : ℕ} {ψ : Chr R} {W : Sp n R → ℂ} {μ : Measure (Sp n R)} {ι : Type} {a : ι → Sp n R → ℂ}
theorem unit_nhds {X : Type} [TopologicalSpace X] {f : X → R} {w : X} (h : ContinuousAt f w) (hu : IsUnit (f w)) :
    {x | IsUnit (f x)} ∈ 𝓝 w := h.preimage_mem_nhds (Units.isOpen.mem_nhds hu)
def cellCoordinates₃ (x : Sp n R) : Fin n × Fin n → R := fun p => piC x p.1 p.2
def symmetrization (c : R) (y : Fin n × Fin n → R) : Sym n R := ⟨of fun i j => c * (y (i, j) + y (j, i)), by
  ext i j; simp [add_comm]⟩
def s0 (ψ : Chr R) (x : Sp n R) : Sp n R := wSp n R * nS (symmetrization ψ.hf (cellCoordinates₃ x))
theorem eA_eq_single_last {z : Fin n} (hz : (z : ℕ) + 1 = n) : eA n R = Pi.single z 1 := by
  funext i
  by_cases e : i = z
  · simp [eA, e, hz]
  · have : ¬ (i : ℕ) + 1 = n := fun h => e (Fin.ext (by omega))
    simp [eA, e, this]
end SymplecticTransfer.E5
end
end
section
open Matrix Filter Topology MeasureTheory BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R] {n : ℕ} {ψ : Chr R} {W : Sp n R → ℂ} {μ : Measure (Sp n R)} {ι : Type} {a : ι → Sp n R → ℂ}
theorem final {X : Type} [MeasurableSpace X] {ν : Measure X} (𝒜 : SubSigmaAlgebra X) {b : X → ℝ} {M M' : X → ℂ} (b0 : ∀ x, 0 ≤ b x)
    (hi : Integrable (fun x => (b x : ℂ) * M x) ν) (h : Van 𝒜.m ν fun x => (b x : ℂ) * M x)
    (hM : Measurable[𝒜.m] M') (e : M' =ᵐ[ν] M) : ∀ᵐ x ∂ν, (b x : ℂ) * M x = 0 := by
  have bd : ∀ t : ℂ, ‖starRingEnd ℂ t / (1 + ‖t‖ : ℝ)‖ ≤ 1 := fun t => by
    have : 0 < 1 + ‖t‖ := by positivity
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg this.le, div_le_one this]; linarith
  have ct : Continuous fun t : ℂ => starRingEnd ℂ t / (1 + ‖t‖ : ℝ) :=
    Complex.continuous_conj.div (by fun_prop) fun t => Complex.ofReal_ne_zero.2 (by positivity)
  have := upgrade 𝒜.le (μ := ν) (K := fun x t => (b x : ℂ) * M x * (starRingEnd ℂ t / (1 + ‖t‖ : ℝ))) hi.norm
    (fun x t => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (bd t))
    (fun x => continuous_const.mul ct) (fun t => (hi.mul_const _).1)
    (fun t E hE => by rw [integral_mul_const, h E hE, zero_mul]) hM Set.univ .univ
  have e2 : (fun x => (b x : ℂ) * M x * (starRingEnd ℂ (M' x) / (1 + ‖M' x‖ : ℝ))) =ᵐ[ν]
      fun x => ((b x * (‖M x‖ ^ 2 / (1 + ‖M x‖)) : ℝ) : ℂ) := e.mono fun x hx => by
    simp only [hx]
    rw [mul_assoc, ← mul_div_assoc, Complex.mul_conj']; push_cast; rfl
  have i2 := (int_bdd hi (ct.measurable.comp (hM.mono 𝒜.le le_rfl)).aestronglyMeasurable fun x => bd _).congr e2
  rw [Measure.restrict_univ, integral_congr_ae e2, integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun x => by have := b0 x; positivity) (by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using i2.re)] at this
  filter_upwards [this] with x hx
  have : (1 + ‖M x‖) ≠ 0 := by positivity
  simpa [this] using hx
end SymplecticTransfer.E5
end
end
