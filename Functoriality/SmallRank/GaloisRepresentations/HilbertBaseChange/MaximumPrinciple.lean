import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
noncomputable section
namespace HilbertGaloisRepresentation.HeckeMaximumPrinciple
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

theorem fin_T : {δ : GLw w 2 ⧸ KOs w 2 | δ.out ∈ HeckeDoubleCoset₂ w 2 1}.Finite := by
  have := (LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := 2) 1).2
  simpa only [mem_T_iff] using this

variable (w) in
def TT : Finset (GLw w 2 ⧸ KOs w 2) := (fin_T (w := w)).toFinset

theorem mem_TT {δ : GLw w 2 ⧸ KOs w 2} : δ ∈ TT w ↔ δ.out ∈ HeckeDoubleCoset₂ w 2 1 := by simp [TT]

theorem card_TT : (TT w).card = qw w + 1 := by
  have h1 := finsum_Tset_eq_sum_subspaces (w := w) (N := 2) (j := 1) (by omega) (M := ℕ) (fun _ => 1)
  have h2 := sum_map_tailProjection (k := kw w) (m := 1) (fun _ => (1 : ℕ)) 1
  have e1 : subspacesOfDimPred (kw w) 1 1 = {⊥} := by
    ext S
    simp only [mem_subspacesOfDimPred, Finset.mem_singleton]
    constructor
    · intro h; exact Submodule.finrank_eq_zero.1 (by omega)
    · rintro rfl; simp
  have e2 : subs (kw w) 1 1 = {⊤} := by
    ext S
    simp only [mem_subspacesOfDim_iff, Finset.mem_singleton]
    constructor
    · intro h; exact Submodule.eq_top_of_finrank_eq (by simp [h])
    · rintro rfl; simp
  rw [e1, e2] at h2
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_singleton, pow_one, card_residueField_eq] at h1 h2
  rw [finsum_eq_sum_of_support_subset _ (s := TT w) (fun δ h => by
    simp only [Function.mem_support] at h
    by_contra h'
    exact h (if_neg (fun e => h' (mem_TT.2 e))))] at h1
  rw [Finset.sum_congr rfl (fun δ hδ => if_pos (mem_TT.1 hδ))] at h1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
  simp only [show 2 - 1 = 1 from rfl] at h1
  have h3 : (subs (kw w) 2 1).card = 1 + qw w := by simpa using h2
  omega

theorem eq_of_sum {ι : Type} (s : Finset ι) (g : ι → ℂ) {v c : ℂ} (hc : ‖c‖ = 1) (hv : v ≠ 0)
    (hb : ∀ j ∈ s, ‖g j‖ ≤ ‖v‖) (hs : ∑ j ∈ s, g j = s.card * c * v) : ∀ j ∈ s, g j = c * v := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc
  have he : c * v ≠ 0 := mul_ne_zero hc0 hv
  set r : ι → ℂ := fun j => g j / (c * v) with hr
  have nb : ∀ j ∈ s, ‖r j‖ ≤ 1 := fun j hj => by
    simp only [hr, norm_div, norm_mul, hc, one_mul]
    exact div_le_one_of_le₀ (hb j hj) (norm_nonneg _)
  have sr : ∑ j ∈ s, r j = s.card := by
    simp only [hr, ← Finset.sum_div, hs]
    field_simp
  have sre : ∑ j ∈ s, (1 - (r j).re) = 0 := by
    rw [Finset.sum_sub_distrib, ← Complex.re_sum, sr]
    simp
  have nn : ∀ j ∈ s, 0 ≤ 1 - (r j).re := fun j hj =>
    sub_nonneg.2 ((Complex.re_le_norm _).trans (nb j hj))
  intro j hj
  have r1 : (r j).re = 1 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 sre j hj
    linarith
  have r2 : (r j).im = 0 := by
    have h := nb j hj
    have h2 : ‖r j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r j)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, r1] at h2
    nlinarith
  have : r j = 1 := Complex.ext r1 r2
  simpa [hr, div_eq_one_iff_eq he] using this

variable {Γ : Type} [Group Γ]

structure MaximumPrincipleData (f : Γ → ℂ) (i : GLw w 2 →* Γ) (c : ℂ) : Prop where
  nc : ‖c‖ = 1
  maximalCompactInvariant : ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x
  t1 : ∀ x, ∑ δ ∈ TT w, f (x * i δ.out) = ((qw w : ℂ) + 1) * c * f x
  t2 : ∀ x, f (x * i (zs w 2)) = c ^ 2 * f x
  fin : (Set.range f).Finite

def Mx (f : Γ → ℂ) (i : GLw w 2 →* Γ) (x : Γ) : Prop := f x ≠ 0 ∧ ∀ h, ‖f (x * i h)‖ ≤ ‖f x‖

variable {f : Γ → ℂ} {i : GLw w 2 →* Γ} {c : ℂ}

theorem Mx.of {x : Γ} (hx : Mx f i x) {a : GLw w 2} {s : ℂ} (hs : ‖s‖ = 1) (e : f (x * i a) = s * f x) :
    Mx f i (x * i a) := by
  have n : ‖f (x * i a)‖ = ‖f x‖ := by rw [e, norm_mul, hs, one_mul]
  refine ⟨fun h => hx.1 (norm_eq_zero.1 (by rw [← n, h, norm_zero])), fun h => ?_⟩
  rw [n, mul_assoc, ← map_mul]
  exact hx.2 _

namespace MaximumPrincipleData
variable (P : MaximumPrincipleData f i c)
include P

theorem c0 : c ≠ 0 := fun e => by have := P.nc; simp [e] at this

theorem step {x : Γ} (hx : Mx f i x) {a : GLw w 2} (ha : a ∈ HeckeDoubleCoset₂ w 2 1) : f (x * i a) = c * f x := by
  obtain ⟨k, hk, e⟩ := out_mk (K := KOs w 2) a
  have hm : ((a : GLw w 2 ⧸ KOs w 2)) ∈ TT w := mem_TT.2 (by rw [e]; exact LocalHeckeLift.mul_mem_Tset_right hk ha)
  have := eq_of_sum (TT w) (fun δ => f (x * i δ.out)) P.nc hx.1 (fun δ _ => hx.2 _)
    (by rw [P.t1 x, card_TT]; push_cast; ring) _ hm
  simp only [e, map_mul] at this
  rwa [← mul_assoc, P.maximalCompactInvariant k hk] at this

theorem z_inv (x : Γ) : f (x * i (zs w 2)⁻¹) = (c ^ 2)⁻¹ * f x := by
  have := P.t2 (x * i (zs w 2)⁻¹)
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
  rw [this, inv_mul_cancel_left₀ (pow_ne_zero _ P.c0)]

theorem step_inv {x : Γ} (hx : Mx f i x) {a : GLw w 2} (ha : a ∈ HeckeDoubleCoset₂ w 2 1) : f (x * i a⁻¹) = c⁻¹ * f x := by
  have hb : zs w 2 * a⁻¹ ∈ HeckeDoubleCoset₂ w 2 1 := (inv_T (N := 2) (j := 1) (by omega) a⁻¹).1 (by simpa using ha)
  have e : a⁻¹ = (zs w 2 * a⁻¹) * (zs w 2)⁻¹ := by rw [zs_mul_comm]; group
  rw [e, map_mul, ← mul_assoc, P.z_inv, P.step hx hb, ← mul_assoc]
  congr 1
  have := P.c0
  field_simp

variable (f i c) in
def H : Subgroup (GLw w 2) where
  carrier := {h | ∃ n : ℤ, Valued.v h.val.det = WithZero.exp (-n) ∧
    ∀ x, Mx f i x → f (x * i h) = c ^ n * f x ∧ f (x * i h⁻¹) = c ^ (-n) * f x}
  one_mem' := ⟨0, by simp, fun x _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    have nz : ∀ k : ℤ, ‖c ^ k‖ = 1 := fun k => by rw [norm_zpow, P.nc, _root_.one_zpow]
    refine ⟨n + m, ?_, fun x hx => ?_⟩
    · rw [Units.val_mul, det_mul, map_mul, hn, hm, ← WithZero.exp_add]; congr 1; ring
    · have x1 := Mx.of hx (nz n) (ha x hx).1
      have x2 := Mx.of hx (nz (-m)) (hb x hx).2
      constructor
      · rw [map_mul, ← mul_assoc, (hb _ x1).1, (ha x hx).1, ← mul_assoc, zpow_add₀ P.c0, mul_comm (c ^ n)]
      · rw [_root_.mul_inv_rev, map_mul, ← mul_assoc, (ha _ x2).2, (hb x hx).2, ← mul_assoc, ← zpow_add₀ P.c0]
        congr 2; ring
  inv_mem' := by
    rintro a ⟨n, hn, ha⟩
    refine ⟨-n, ?_, fun x hx => ?_⟩
    · have e : Valued.v a.val.det * Valued.v (a⁻¹).val.det = 1 := by
        rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel]; simp
      rw [hn] at e
      have e2 : WithZero.exp n * WithZero.exp (-n) = 1 := by rw [← WithZero.exp_add]; simp
      rw [neg_neg]
      calc _ = (WithZero.exp n * WithZero.exp (-n)) * Valued.v (a⁻¹).val.det := by rw [e2, one_mul]
        _ = _ := by rw [mul_assoc, e, mul_one]
    · simpa [inv_inv] using And.comm.1 (ha x hx)

theorem K_H {k : GLw w 2} (hk : k ∈ KOs w 2) : k ∈ H f i c P :=
  ⟨0, by simpa using v_det_K hk, fun x _ => ⟨by simp [P.maximalCompactInvariant k hk], by simpa using P.maximalCompactInvariant _ (inv_mem hk) x⟩⟩

theorem T_H {a : GLw w 2} (ha : a ∈ HeckeDoubleCoset₂ w 2 1) : a ∈ H f i c P :=
  ⟨1, by simpa using v_det_T (N := 2) (j := 1) (by omega) ha, fun x hx =>
    ⟨by simpa using P.step hx ha, by simpa using P.step_inv hx ha⟩⟩

variable (w) in
def DiagonalTorusEmbedding : (Ew E w)ˣ →* GLw w 2 where
  toFun := LocalHeckeLift.dj 1
  map_one' := Units.ext (by rw [LocalHeckeLift.partialDiagonal_val]; ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply])
  map_mul' := LocalHeckeLift.dj_map_mul 1

theorem D_H (x : (Ew E w)ˣ) : DiagonalTorusEmbedding w x ∈ H f i c P := by
  have hx : Valued.v x.val ≠ 0 := by simp
  set n : ℤ := -WithZero.log (Valued.v x.val) with hn
  have e : Valued.v x.val = WithZero.exp (-n) := by rw [hn, neg_neg, WithZero.exp_log hx]
  have hp : DiagonalTorusEmbedding w (pw w) ∈ H f i c P := P.T_H (diagUniformizer_mem_heckeDoubleCoset 1)
  have hy : Valued.v (x * (pw w) ^ (-n)).val = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, e, valuation_uniformizer₃, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have : x = (x * (pw w) ^ (-n)) * (pw w) ^ n := by group
  rw [this, map_mul, map_zpow]
  exact mul_mem (P.K_H (LocalHeckeLift.partialDiagonal_mem_integral 1 hy)) (zpow_mem hp n)

theorem diagonal_mem_H (t : Fin 2 → (Ew E w)ˣ) : SymplecticTransfer.dg t ∈ H f i c P := by
  have hP : SymplecticTransfer.permGL (Ew E w) (Equiv.swap (0 : Fin 2) 1) ∈ KOs w 2 := by
    rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.permGL_mem _
  set Q := SymplecticTransfer.permGL (Ew E w) (Equiv.swap (0 : Fin 2) 1)
  have hY : (Q⁻¹ * DiagonalTorusEmbedding w (t 1) * Q).val = diagonal ![1, (t 1).val] := by
    refine Matrix.ext fun a b => ?_
    rw [mul_assoc, SymplecticTransfer.permGL_inv_mul, SymplecticTransfer.mul_permGL]
    show (LocalHeckeLift.dj 1 (t 1) : GLw w 2).val _ _ = _
    rw [LocalHeckeLift.partialDiagonal_val]
    fin_cases a <;> fin_cases b <;> simp
  have : SymplecticTransfer.dg t = DiagonalTorusEmbedding w (t 0) * (Q⁻¹ * DiagonalTorusEmbedding w (t 1) * Q) := by
    refine Units.ext ?_
    rw [Units.val_mul, hY]
    show (SymplecticTransfer.dg t).val = (LocalHeckeLift.dj 1 (t 0) : GLw w 2).val * _
    rw [LocalHeckeLift.partialDiagonal_val, diagonal_mul_diagonal]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [SymplecticTransfer.dg]
  rw [this]
  exact mul_mem (P.D_H _) (mul_mem (mul_mem (inv_mem (P.K_H hP)) (P.D_H _)) (P.K_H hP))

theorem H_top (g : GLw w 2) : g ∈ H f i c P := by
  obtain ⟨k, hk, t, k', hk', rfl⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
  rw [← LocalHeckeLift.kos_eq] at hk hk'
  exact mul_mem (mul_mem (P.K_H hk) (P.diagonal_mem_H t)) (P.K_H hk')

theorem act {x : Γ} (hx : Mx f i x) (h : GLw w 2) : Mx f i (x * i h) := by
  obtain ⟨n, -, e⟩ := P.H_top h
  exact Mx.of hx (by rw [norm_zpow, P.nc, _root_.one_zpow]) (e x hx).1

theorem apply_mul_eq_of_max_of_det_eq_one {x : Γ} (hx : Mx f i x) {h : GLw w 2} (hd : h.val.det = 1) : f (x * i h) = f x := by
  obtain ⟨n, hn, e⟩ := P.H_top h
  rw [hd, map_one] at hn
  have : n = 0 := by
    have := WithZero.exp_injective (hn.symm.trans (by simp : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0))
    omega
  simpa [this] using (e x hx).1

theorem det (y : Γ) {h : GLw w 2} (hd : h.val.det = 1) : f (y * i h) = f y := by
  by_cases hy : ∃ h', f (y * i h') ≠ 0
  · obtain ⟨h', hh'⟩ := hy
    have hf : (Set.range fun g => ‖f (y * i g)‖).Finite :=
      (P.fin.image (‖·‖)).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩)
    obtain ⟨_, ⟨h₀, rfl⟩, hm⟩ := Set.exists_max_image _ id hf ⟨_, ⟨h', rfl⟩⟩
    have hx : Mx f i (y * i h₀) := by
      refine ⟨fun e => hh' ?_, fun g => ?_⟩
      · have := hm _ ⟨h', rfl⟩
        simp only [id, e, norm_zero] at this
        exact norm_le_zero_iff.1 this
      · have := hm _ ⟨h₀ * g, rfl⟩
        simpa [mul_assoc] using this
    have := P.act hx h₀⁻¹
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this
    exact P.apply_mul_eq_of_max_of_det_eq_one this hd
  · simp only [not_exists, not_not] at hy
    have := hy 1
    rw [map_one, mul_one] at this
    rw [hy, this]
end MaximumPrincipleData
end HilbertGaloisRepresentation.HeckeMaximumPrinciple
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

variable (w) in
abbrev un : Ew E w := (SymplecticTransfer.unif w).val

theorem uniformizer_ne_zero₁₃ : un w ≠ 0 := (SymplecticTransfer.unif w).ne_zero

variable (w) in
def eta : GLw w 2 := ⟨!![0, 1; un w, 0], !![0, (un w)⁻¹; 1, 0], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃]⟩

variable (w) in
def zu : GLw w 2 := ⟨!![un w, 0; 0, un w], !![(un w)⁻¹, 0; 0, (un w)⁻¹], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃]⟩

theorem eta_sq : eta w * eta w = zu w :=
  Units.ext (by simp [eta, zu, Matrix.mul_fin_two])

theorem zu_mul_comm (g : GLw w 2) : zu w * g = g * zu w := by
  refine Units.ext ?_
  simp only [Units.val_mul, zu]
  rw [Matrix.eta_fin_two g.val]
  simp [Matrix.mul_fin_two, mul_comm]

theorem mul_zu_comm (g : GLw w 2) : g * zu w = zu w * g := (zu_mul_comm g).symm

theorem conj_val (k : GLw w 2) : (eta w * k * (eta w)⁻¹).val =
    !![k.val 1 1, k.val 1 0 / un w; k.val 0 1 * un w, k.val 0 0] := by
  have e : ((eta w)⁻¹).val = !![0, (un w)⁻¹; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, e]
  show !![0, 1; un w, 0] * k.val * _ = _
  rw [Matrix.eta_fin_two k.val]
  simp [Matrix.mul_fin_two, uniformizer_ne_zero₁₃, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

theorem conj_inv (k : GLw w 2) : (eta w)⁻¹ * k * eta w = eta w * k * (eta w)⁻¹ := by
  have h : (eta w * eta w) * k = k * (eta w * eta w) := by rw [eta_sq, zu_mul_comm]
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc (eta w) (eta w) k,  h]

theorem conj_det (g k : GLw w 2) : (g * k * g⁻¹).val.det = k.val.det := by
  have : g.val.det * (g⁻¹).val.det = 1 := by rw [← det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm g.val.det, mul_assoc, this, mul_one]

theorem norm_uniformizer_eq_inv_qv : ‖un w‖ = (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.norm_unif w

theorem conj_I {k : GLw w 2} (hk : k ∈ AutomorphicRepresentationsGL.Iw w 2) : eta w * k * (eta w)⁻¹ ∈ AutomorphicRepresentationsGL.Iw w 2 := by
  obtain ⟨h1, h2⟩ := SimpleTraceFormula.Iw.mem_I.1 hk
  obtain ⟨h3, h4⟩ := SymplecticTransfer.mem_integralGL_iff_norm_det.1 h1
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have hc : ‖k.val 1 0‖ ≤ (SymplecticTransfer.qv w)⁻¹ := (SymplecticTransfer.norm_lt_one_iff _).1 (h2 1 0 (by simp))
  have hb : ‖k.val 0 1‖ ≤ 1 := h3 0 1
  have q1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  have c01 : ‖k.val 1 0 / un w‖ ≤ 1 := by
    rw [norm_div, norm_uniformizer_eq_inv_qv]
    exact div_le_one_of_le₀ hc (inv_pos.2 q0).le
  have c10 : ‖k.val 0 1 * un w‖ < 1 := by
    rw [norm_mul, norm_uniformizer_eq_inv_qv]
    exact (mul_le_of_le_one_left (inv_pos.2 q0).le hb).trans_lt q1
  refine SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, by rw [conj_det, h4]⟩, fun a b e => ?_⟩
  · rw [conj_val]
    fin_cases a <;> fin_cases b
    · exact h3 1 1
    · exact c01
    · exact c10.le
    · exact h3 0 0
  · have e' : a = 1 ∧ b = 0 := by omega
    obtain ⟨rfl, rfl⟩ := e'
    rw [conj_val]
    exact c10

theorem mem_I_iff {k : GLw w 2} (hk : k ∈ KOs w 2) : (eta w)⁻¹ * k * eta w ∈ KOs w 2 ↔ k ∈ AutomorphicRepresentationsGL.Iw w 2 := by
  rw [conj_inv, LocalHeckeLift.kos_eq]
  constructor
  · intro h
    have h1 : ‖k.val 1 0 / un w‖ ≤ 1 := by
      have := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 h).1 0 1
      rwa [conj_val] at this
    have q1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
    have q0 : (0 : ℝ) < (SymplecticTransfer.qv w)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)
    rw [norm_div, norm_uniformizer_eq_inv_qv, div_le_one q0] at h1
    rw [LocalHeckeLift.kos_eq] at hk
    refine SimpleTraceFormula.Iw.mem_I.2 ⟨hk, fun a b e => ?_⟩
    have e' : a = 1 ∧ b = 0 := by omega
    obtain ⟨rfl, rfl⟩ := e'
    exact h1.trans_lt q1
  · intro h
    exact SimpleTraceFormula.Iw.I_le (conj_I h)

theorem valuation_uniformizer_eq_exp_neg_one : Valued.v (un w) = WithZero.exp (-1 : ℤ) := by
  have q1 : (1 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have n1 : ‖un w‖ < 1 := by rw [norm_uniformizer_eq_inv_qv]; exact inv_lt_one_of_one_lt₀ q1
  have v1 : Valued.v (CC.pw w).val < 1 := by
    rw [CC.valuation_uniformizer₃, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have p1 : ‖(CC.pw w).val‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2 v1
  have p2 : ‖(CC.pw w).val‖ ≤ ‖un w‖ := by rw [norm_uniformizer_eq_inv_qv]; exact (SymplecticTransfer.norm_lt_one_iff _).1 p1
  have n0 : ‖un w‖ ≠ 0 := norm_ne_zero_iff.2 uniformizer_ne_zero₁₃
  have p3 : Valued.v ((CC.pw w).val / un w) ≤ 1 := (LocalHeckeLift.nv' _).1 (by
    rw [norm_div]; exact div_le_one_of_le₀ p2 (norm_nonneg _))
  have hv : Valued.v (un w) ≠ 0 := by simp [uniformizer_ne_zero₁₃]
  have u1 : Valued.v (un w) < 1 := Valued.toNormedField.norm_lt_one_iff.1 n1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v (un w) = WithZero.exp n := ⟨_, (WithZero.exp_log hv).symm⟩
  rw [map_div₀, CC.valuation_uniformizer₃, hn, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp] at p3
  rw [hn, ← WithZero.exp_zero, WithZero.exp_lt_exp] at u1
  rw [hn]
  congr 1
  omega

variable (w) in
def sw : GLw w 2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
  by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

theorem sw_mem_KO : sw w ∈ IntegralGLSet w 2 := by
  have h : ∀ a b, Valued.v ((sw w).val a b) ≤ 1 := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [sw]
  have h' : (sw w)⁻¹ = sw w := inv_eq_of_mul_eq_one_left (Units.ext (by simp [sw, Matrix.mul_fin_two, Matrix.one_fin_two]))
  exact ⟨h, by rw [h']; exact h⟩

theorem eta_T : eta w ∈ HeckeDoubleCoset₂ w 2 1 := by
  refine ⟨sw w, sw_mem_KO, 1, (LocalHeckeLift.mem_kos _).1 (one_mem _), un w, valuation_uniformizer_eq_exp_neg_one, ?_⟩
  have hd : Matrix.diagonal (fun i : Fin 2 => if i.val < 1 then un w else 1) = !![un w, 0; 0, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  show !![0, 1; un w, 0] = !![0, 1; 1, 0] * _ * (1 : Matrix (Fin 2) (Fin 2) (Ew E w))
  rw [mul_one, hd]
  simp [Matrix.mul_fin_two]

variable (w) in
abbrev IwahoriCosetSpace : Type := KOs w 2 ⧸ (AutomorphicRepresentationsGL.Iw w 2).subgroupOf (KOs w 2)

variable (w) in
def fw (k : IwahoriCosetSpace w) : GLw w 2 ⧸ KOs w 2 := ((k.out.1 * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2)

theorem fw_injective₂ : Function.Injective (fw w) := by
  intro a b e
  have h := QuotientGroup.eq.1 e
  have h' : (eta w)⁻¹ * (a.out.1⁻¹ * b.out.1) * eta w ∈ KOs w 2 := by
    convert h using 1; group
  have hm := (mem_I_iff (mul_mem (inv_mem a.out.2) b.out.2)).1 h'
  rw [← a.out_eq, ← b.out_eq]
  exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using hm)

theorem fw_mk_eq_mul_eta {k : GLw w 2} (hk : k ∈ KOs w 2) :
    fw w ((⟨k, hk⟩ : KOs w 2) : IwahoriCosetSpace w) = ((k * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2) := by
  obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul ((AutomorphicRepresentationsGL.Iw w 2).subgroupOf (KOs w 2)) (⟨k, hk⟩ : KOs w 2)
  have hc : c.1.1 ∈ AutomorphicRepresentationsGL.Iw w 2 := Subgroup.mem_subgroupOf.1 c.2
  refine QuotientGroup.eq.2 ?_
  have := (mem_I_iff (inv_mem c.1.2)).2 (inv_mem hc)
  rw [e]
  convert this using 1
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
  group

theorem fw_out_mem_Tset (k : IwahoriCosetSpace w) : (fw w k).out ∈ HeckeDoubleCoset₂ w 2 1 := by
  obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 2) (k.out.1 * eta w)
  show Quotient.out ((k.out.1 * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2) ∈ _
  erw [e]
  exact LocalHeckeLift.mul_mem_Tset_right hc (LocalHeckeLift.mul_mem_Tset_left k.out.2 eta_T)

instance : Finite (IwahoriCosetSpace w) := Finite.of_injective (β := TT w) (fun k => ⟨fw w k, mem_TT.2 (fw_out_mem_Tset k)⟩)
  fun _ _ e => fw_injective₂ (congrArg Subtype.val e)

instance : Fintype (IwahoriCosetSpace w) := Fintype.ofFinite _

theorem TT_eq : TT w = Finset.univ.image (fw w) := by
  ext δ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_TT]
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, e⟩ := LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset h (eta_T (w := w))
    refine ⟨((⟨u, hu⟩ : KOs w 2) : IwahoriCosetSpace w), ?_⟩
    rw [fw_mk_eq_mul_eta, ← QuotientGroup.out_eq' δ, e]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hv)
  · rintro ⟨k, rfl⟩
    exact fw_out_mem_Tset k

theorem card_iwahori_cosets_eq_qw_add_one : Fintype.card (IwahoriCosetSpace w) = qw w + 1 := by
  rw [← card_TT (w := w), TT_eq, Finset.card_image_of_injective _ fw_injective₂, Finset.card_univ]

section hecke
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w 2 →* Module.End ℂ V} {y : V}

theorem hecke_T_one_eq_sum_iwahori_cosets (hy : y ∈ subgroupFixedVectors (KOs w 2) ρ) :
    hk (KOs w 2) ρ (HeckeIndicator₂ w 2 1) y = ∑ k : IwahoriCosetSpace w, ρ (k.out.1 * eta w) y := by
  rw [LocalHeckeLift.heckeOperator_eq_finsum (LocalHeckeLift.heckeFunction_heckeIndicator 1), finsum_eq_sum_of_support_subset (s := TT w) _ (fun δ h => by
    simp only [Function.mem_support] at h
    by_contra h'
    refine h ?_
    rw [show HeckeIndicator₂ w 2 1 δ.out = 0 from Set.indicator_of_notMem (fun e => h' (mem_TT.2 e)) _, zero_smul]),
    TT_eq, Finset.sum_image fun _ _ _ _ e => fw_injective₂ e]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 2) (k.out.1 * eta w)
  rw [show HeckeIndicator₂ w 2 1 (fw w k).out = 1 from Set.indicator_of_mem (fw_out_mem_Tset k) _, one_smul]
  show ρ (Quotient.out ((k.out.1 * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2)) y = _
  erw [e]
  exact Hk.fix_mul hy _ hc

theorem zu_mem_Tset : zu w ∈ HeckeDoubleCoset₂ w 2 2 := by
  refine ⟨1, (LocalHeckeLift.mem_kos _).1 (one_mem _), 1, (LocalHeckeLift.mem_kos _).1 (one_mem _), un w, valuation_uniformizer_eq_exp_neg_one, ?_⟩
  have hd : Matrix.diagonal (fun i : Fin 2 => if i.val < 2 then un w else 1) = !![un w, 0; 0, un w] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  show !![un w, 0; 0, un w] = (1 : Matrix (Fin 2) (Fin 2) (Ew E w)) * _ * (1 : Matrix (Fin 2) (Fin 2) (Ew E w))
  rw [mul_one, one_mul, hd]

theorem hecke_T_two_eq_apply_zu (hy : y ∈ subgroupFixedVectors (KOs w 2) ρ) : hk (KOs w 2) ρ (HeckeIndicator₂ w 2 2) y = ρ (zu w) y := by
  rw [LocalHeckeLift.heckeOperator_eq_finsum (LocalHeckeLift.heckeFunction_heckeIndicator 2), finsum_eq_single _ ((zu w : GLw w 2) : GLw w 2 ⧸ KOs w 2) (fun δ h => ?_)]
  · obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 2) (zu w)
    have : Quotient.out ((zu w : GLw w 2) : GLw w 2 ⧸ KOs w 2) ∈ HeckeDoubleCoset₂ w 2 2 := by
      erw [e]; exact LocalHeckeLift.mul_mem_Tset_right hc zu_mem_Tset
    rw [show HeckeIndicator₂ w 2 2 _ = 1 from Set.indicator_of_mem this _, one_smul]
    show ρ (Quotient.out ((zu w : GLw w 2) : GLw w 2 ⧸ KOs w 2)) y = _
    erw [e]
    exact Hk.fix_mul hy _ hc
  · rw [show HeckeIndicator₂ w 2 2 δ.out = 0 from Set.indicator_of_notMem (fun hm => h ?_) _, zero_smul]
    obtain ⟨u, hu, v, hv, e⟩ := LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset hm (zu_mem_Tset (w := w))
    rw [← QuotientGroup.out_eq' δ, e, mul_zu_comm u, mul_assoc]
    exact QuotientGroup.mk_mul_of_mem _ (mul_mem hu hv)
end hecke

theorem e_fact {k k' : GLw w 2} (hk : k ∈ KOs w 2) (hk' : k' ∈ KOs w 2) :
    ∃ κ ∈ KOs w 2, ∃ g : GLw w 2, g.val.det = 1 ∧ k * eta w * (k' * eta w) * κ = zu w * g := by
  set D := Matrix.GeneralLinearGroup.det (n := Fin 2) (R := Ew E w) with hD
  set d := D k * D k' with hdd
  have v1 : Valued.v d.val = 1 := by
    simp only [hdd, Units.val_mul, map_mul]
    rw [show (D k).val = k.val.det from rfl, show (D k').val = k'.val.det from rfl, v_det_K hk, v_det_K hk', one_mul]
  have v2 : Valued.v (d⁻¹).val = 1 := by simp [v1]
  refine ⟨LocalHeckeLift.dj 1 d⁻¹, LocalHeckeLift.partialDiagonal_mem_integral 1 v2, (zu w)⁻¹ * (k * eta w * (k' * eta w) * LocalHeckeLift.dj 1 d⁻¹), ?_, by group⟩
  have e1 : D (LocalHeckeLift.dj 1 d⁻¹) = d⁻¹ := Units.ext (by
    show (LocalHeckeLift.dj 1 d⁻¹ : GLw w 2).val.det = _
    rw [LocalHeckeLift.partialDiagonal_val, Matrix.det_diagonal, Fin.prod_univ_two]; simp)
  have e2 : D (zu w) = D (eta w) * D (eta w) := by rw [← eta_sq, map_mul]
  have : D ((zu w)⁻¹ * (k * eta w * (k' * eta w) * LocalHeckeLift.dj 1 d⁻¹)) = 1 := by
    apply Units.ext
    simp only [map_mul, map_inv, e1, e2]
    simp only [hdd, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one]
    field_simp
  exact congrArg Units.val this
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] (i : GLw w 2 →* Γ)

theorem rightTranslation_apply₅ (g : Γ) (f : Γ → ℂ) (x : Γ) : UnitarySimilitudeShimura.rt Γ g f x = f (x * g) := rfl

def trK (f : Γ → ℂ) (x : Γ) : ℂ := ∑ k : IwahoriCosetSpace w, f (x * i k.out.1)

theorem finsum_translate_eq_iwahoriTrace (f : Γ → ℂ) : (∑ᶠ k : IwahoriCosetSpace w, SymplecticTransfer.rt (i k.out.1) f) = trK i f := by
  rw [finsum_eq_sum_of_fintype]
  funext x
  simp [trK, SymplecticTransfer.rt, Finset.sum_apply]

def IsInvariantUnderMaximalCompact (f : Γ → ℂ) : Prop := ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x

abbrev TT' (j : ℕ) : Module.End ℂ (Γ → ℂ) := hk (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i) (HeckeIndicator₂ w 2 j)

variable {i}

theorem IsInvariantUnderMaximalCompact.fix {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) : f ∈ subgroupFixedVectors (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i) :=
  Hk.mem_subgroupFixedVectors₂.2 fun a ha => funext fun x => hf a ha x

theorem IsInvariantUnderMaximalCompact.of_fix {f : Γ → ℂ} (hf : f ∈ subgroupFixedVectors (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i)) : IsInvariantUnderMaximalCompact i f :=
  fun a ha x => congrFun (Hk.mem_subgroupFixedVectors₂.1 hf a ha) x

theorem IsInvariantUnderMaximalCompact.T {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) (j : ℕ) : IsInvariantUnderMaximalCompact i (TT' i j f) :=
  IsInvariantUnderMaximalCompact.of_fix (Hk.heckeOperator_mem_fixedVectors₃ (LocalHeckeLift.heckeFunction_heckeIndicator j) hf.fix)

theorem T1_apply {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) (x : Γ) :
    TT' i 1 f x = ∑ k : IwahoriCosetSpace w, f (x * i (k.out.1 * eta w)) := by
  rw [TT', hecke_T_one_eq_sum_iwahori_cosets hf.fix]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [MonoidHom.comp_apply, rightTranslation_apply₅]

theorem T2_apply {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) (x : Γ) : TT' i 2 f x = f (x * i (zu w)) := by
  rw [TT', hecke_T_two_eq_apply_zu hf.fix]; rfl

theorem iwahoriTrace_translate_eta {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) : trK i (SymplecticTransfer.rt (i (eta w)) f) = TT' i 1 f := by
  funext x
  rw [T1_apply hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [SymplecticTransfer.rt, mul_assoc]

theorem iwahoriTrace_eq_smul_of_invariant {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) : trK i f = ((qw w : ℂ) + 1) • f := by
  funext x
  simp only [trK, fun k : IwahoriCosetSpace w => hf _ k.out.2 x, Finset.sum_const, Finset.card_univ, card_iwahori_cosets_eq_qw_add_one, Pi.smul_apply,
    smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

theorem iwahoriTrace_translate_eta_eta {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) :
    trK i (SymplecticTransfer.rt (i (eta w)) (SymplecticTransfer.rt (i (eta w)) f)) = ((qw w : ℂ) + 1) • TT' i 2 f := by
  funext x
  have : ∀ k : IwahoriCosetSpace w, SymplecticTransfer.rt (i (eta w)) (SymplecticTransfer.rt (i (eta w)) f) (x * i k.out.1) = f (x * i (zu w)) := fun k => by
    simp only [SymplecticTransfer.rt, mul_assoc, ← map_mul, eta_sq, mul_zu_comm]
    rw [map_mul, ← mul_assoc, hf _ k.out.2]
  simp only [trK, this, Finset.sum_const, Finset.card_univ, card_iwahori_cosets_eq_qw_add_one, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    T2_apply hf]
  push_cast; ring

theorem e_mod (A : AddSubgroup ℂ) {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f)
    (hD : ∀ x (g : GLw w 2), g.val.det = 1 → f (x * i g) - f x ∈ A) (x : Γ) :
    TT' i 1 (TT' i 1 f) x - ((qw w : ℂ) + 1) ^ 2 * TT' i 2 f x ∈ A := by
  rw [T1_apply (hf.T 1), T2_apply hf]
  simp only [T1_apply hf]
  have e : ((qw w : ℂ) + 1) ^ 2 * f (x * i (zu w)) = ∑ k : IwahoriCosetSpace w, ∑ k' : IwahoriCosetSpace w, f (x * i (zu w)) := by
    simp only [Finset.sum_const, Finset.card_univ, card_iwahori_cosets_eq_qw_add_one, nsmul_eq_mul]; push_cast; ring
  rw [e, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun k' _ => ?_
  obtain ⟨κ, hκ, g, hg, e⟩ := e_fact k.out.2 k'.out.2
  have e2 : i (k.out.1 * eta w) * i (k'.out.1 * eta w) * i κ = i (zu w) * i g := by
    rw [← map_mul, ← map_mul, ← map_mul, e]
  have : f (x * i (k.out.1 * eta w) * i (k'.out.1 * eta w)) = f (x * i (zu w) * i g) := by
    rw [← hf κ hκ, mul_assoc, mul_assoc, ← mul_assoc (i _), e2, mul_assoc]
  rw [this]
  exact hD _ g hg

end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ]

theorem sum_translate {M : Type} [AddCommMonoid M] (F : GLw w 2 → M) (hF : ∀ g, ∀ j ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2, F (g * j) = F g)
    {c : GLw w 2} (hc : c ∈ KOs w 2) : ∑ k : IwahoriCosetSpace w, F (c * k.out.1) = ∑ k : IwahoriCosetSpace w, F k.out.1 := by
  let σ : IwahoriCosetSpace w ≃ IwahoriCosetSpace w := MulAction.toPerm (⟨c, hc⟩ : KOs w 2)
  have h : ∀ k : IwahoriCosetSpace w, F (c * k.out.1) = F (σ k).out.1 := fun k => by
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul ((AutomorphicRepresentationsGL.Iw (K := E) w 2).subgroupOf (KOs w 2)) (⟨c, hc⟩ * k.out : KOs w 2)
    have e' : σ k = ((⟨c, hc⟩ * k.out : KOs w 2) : IwahoriCosetSpace w) := by
      show (⟨c, hc⟩ : KOs w 2) • k = _
      conv_lhs => rw [← k.out_eq']
      rfl
    rw [e', e, Subgroup.coe_mul, Subgroup.coe_mul]
    exact (hF _ _ (Subgroup.mem_subgroupOf.1 j.2)).symm
  simp only [h]
  exact Equiv.sum_comp σ (fun k => F k.out.1)

structure Lc (i : GLw w 2 →* Γ) (p : Γ →* GLw w 2) (U : Subgroup Γ) : Prop where
  pa : ∀ h, p (i h) = h
  comm : ∀ h g, p g = 1 → Commute (i h) g
  pU : ∀ u ∈ U, p u ∈ KOs w 2
  iU : ∀ k ∈ KOs w 2, i k ∈ U

variable (w) in
def U' (p : Γ →* GLw w 2) (U : Subgroup Γ) : Subgroup Γ := U ⊓ (AutomorphicRepresentationsGL.Iw (K := E) w 2).comap p

variable {i : GLw w 2 →* Γ} {p : Γ →* GLw w 2} {U : Subgroup Γ} {Δ : Subgroup Γ}

theorem I_K {j : GLw w 2} (hj : j ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2) : j ∈ KOs w 2 := by
  rw [LocalHeckeLift.kos_eq]; exact SimpleTraceFormula.Iw.I_le hj

namespace Lc
variable (L : Lc i p U)
include L

theorem iI {j : GLw w 2} (hj : j ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2) : i j ∈ U' w p U :=
  ⟨L.iU j (I_K hj), by show p (i j) ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2; rw [L.pa]; exact hj⟩

theorem split {u : Γ} (hu : u ∈ U) : i (p u)⁻¹ * u ∈ U' w p U ∧ p (i (p u)⁻¹ * u) = 1 := by
  have h1 : p (i (p u)⁻¹ * u) = 1 := by rw [map_mul, L.pa, inv_mul_cancel]
  exact ⟨⟨mul_mem (L.iU _ (inv_mem (L.pU u hu))) hu, by show p (i (p u)⁻¹ * u) ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2; rw [h1]; exact one_mem _⟩, h1⟩

theorem U'_le : U' w p U ≤ U := inf_le_left

theorem mem_SK_iwahori_level_of_mem_SK {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ U) : f ∈ FormsOfLevel₃ Δ ℂ (U' w p U) :=
  ⟨hf.1, fun k hk x => hf.2 k (L.U'_le hk) x⟩

theorem invariant_of_mem_SK {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ U) : IsInvariantUnderMaximalCompact i f := fun k hk x => hf.2 _ (L.iU k hk) x

theorem iwahoriTrace_mem_SK {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ (U' w p U)) : trK i f ∈ FormsOfLevel₃ Δ ℂ U := by
  refine ⟨fun γ hγ x => ?_, fun u hu x => ?_⟩
  · simp only [trK, mul_assoc, hf.1 γ hγ]
  · obtain ⟨h1, h2⟩ := L.split hu
    have e : ∀ k : IwahoriCosetSpace w, f (x * u * i k.out.1) = f (x * i (p u * k.out.1)) := fun k => by
      have : u = i (p u) * (i (p u)⁻¹ * u) := by rw [map_inv, mul_inv_cancel_left]
      conv_lhs => rw [this]
      rw [mul_assoc, mul_assoc, ← (L.comm k.out.1 _ h2).eq, ← mul_assoc, ← mul_assoc, hf.2 _ h1, map_mul, mul_assoc]
    simp only [trK, e]
    exact sum_translate (fun g => f (x * i g)) (fun g j hj => by rw [map_mul, ← mul_assoc, hf.2 _ (L.iI hj)])
      (L.pU u hu)

theorem eta_mem {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ (U' w p U)) : SymplecticTransfer.rt (i (eta w)) f ∈ FormsOfLevel₃ Δ ℂ (U' w p U) := by
  refine ⟨fun γ hγ x => ?_, fun u hu x => ?_⟩
  · simp only [SymplecticTransfer.rt, mul_assoc, hf.1 γ hγ]
  · obtain ⟨h1, h2⟩ := L.split hu.1
    have hI : p u ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2 := hu.2
    have e : u * i (eta w) = i (eta w) * (i ((eta w)⁻¹ * p u * eta w) * (i (p u)⁻¹ * u)) := by
      have := (L.comm (eta w) _ h2).eq
      rw [map_mul, map_mul, map_inv]
      calc u * i (eta w) = i (p u) * ((i (p u)⁻¹ * u) * i (eta w)) := by rw [map_inv, mul_assoc, mul_inv_cancel_left]
        _ = _ := by rw [← this]; group
    show f (x * u * i (eta w)) = f (x * i (eta w))
    rw [mul_assoc, e, ← mul_assoc, hf.2 _ (mul_mem (L.iI (by rw [conj_inv]; exact conj_I hI)) h1)]

end Lc

variable (Δ) in
def ind (V : Subgroup Γ) (g : Γ) (x : Γ) : ℂ := if ∃ δ ∈ Δ, ∃ u ∈ V, x = δ * g * u then 1 else 0

end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] {i : GLw w 2 →* Γ}

variable (i) in
def levelRaisingOperator : Module.End ℂ (Γ → ℂ) := TT' i 1 * TT' i 1 - (((qw w : ℂ) + 1) ^ 2) • TT' i 2

variable {p : Γ →* GLw w 2} {V : Subgroup Γ} {Δ : Subgroup Γ}

theorem eig_t {α : Fin 2 → ℂ} {y : Γ → ℂ} (h : EigV w 2 ((UnitarySimilitudeShimura.rt Γ).comp i) y α) :
    TT' i 1 y = (α 0 + α 1) • y ∧ (qw w : ℂ) • TT' i 2 y = (α 0 * α 1) • y := by
  obtain ⟨-, t, ht, hp⟩ := h
  have e : ∏ a, (X - Polynomial.C (α a)) = X ^ 2 + Polynomial.C (-(α 0 + α 1)) * X + Polynomial.C (α 0 * α 1) := by
    rw [Fin.prod_univ_two]; simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]; ring
  rw [e] at hp
  have c1 := congrArg (coeff · 1) hp
  have c0 := congrArg (coeff · 0) hp
  simp [hpoly, Finset.sum_range_succ, coeff_monomial, coeff_X, coeff_C] at c1 c0
  refine ⟨by rw [TT', ht 1 (by norm_num)]; congr 1; linear_combination -c1, ?_⟩
  rw [TT', ht 2 (by norm_num), smul_smul, c0]

theorem qw_cast_ne_zero : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [← card_residueField_eq]; exact Fintype.card_ne_zero)

theorem eig_t2 {α : Fin 2 → ℂ} {y : Γ → ℂ} (h : EigV w 2 ((UnitarySimilitudeShimura.rt Γ).comp i) y α) :
    TT' i 2 y = (α 0 * α 1 / qw w) • y := by
  have h2 := (eig_t h).2
  have : TT' i 2 y = ((qw w : ℂ))⁻¹ • ((qw w : ℂ) • TT' i 2 y) := by rw [smul_smul, inv_mul_cancel₀ qw_cast_ne_zero, one_smul]
  rw [this, h2, smul_smul]
  congr 1
  have := qw_cast_ne_zero (w := w)
  field_simp

theorem eop_eq_smul_of_eigenvector {α : Fin 2 → ℂ} {y : Γ → ℂ} (h : EigV w 2 ((UnitarySimilitudeShimura.rt Γ).comp i) y α) :
    levelRaisingOperator i y = ((α 0 + α 1) ^ 2 - ((qw w : ℂ) + 1) ^ 2 * (α 0 * α 1 / qw w)) • y := by
  have h1 := (eig_t h).1
  have h2' := eig_t2 h
  simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, h1, map_smul, h2']
  module

theorem eop_eq_zero_of_det_one_invariant {φ : Γ → ℂ} (hK : IsInvariantUnderMaximalCompact i φ) (hD : ∀ x (g : GLw w 2), g.val.det = 1 → φ (x * i g) = φ x) :
    levelRaisingOperator i φ = 0 := by
  funext x
  have := e_mod ⊥ hK (fun x g hg => by rw [hD x g hg, sub_self]; exact AddSubgroup.zero_mem _) x
  rw [AddSubgroup.mem_bot] at this
  simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, this]
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {d : CMQuaternionData}

theorem spl {w : Pl d.K} (h : SplitE d.E₀ w) : conjPlace d.K w ≠ w := by
  obtain ⟨x, h1, -, h2⟩ := h
  intro e; rw [e] at h2; exact h2 h1

variable (d) in
def iOf (w : Pl d.K) : GLw w 2 →* d.Γ := if h : ∃ i, IsSplitPlaceEmbedding d.C w i then h.choose else 1

section kit
variable (kit : AdelicUnitaryGroupFacts d)
include kit

theorem iOf_spec {w : Pl d.K} (hw : conjPlace d.K w ≠ w) : IsSplitPlaceEmbedding d.C w (iOf d w) := by
  obtain ⟨i, hi, -⟩ := kit.inc w hw
  have h : ∃ i, IsSplitPlaceEmbedding d.C w i := ⟨i, hi⟩
  simp only [iOf, dif_pos h]
  exact h.choose_spec

theorem iOf_eq {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) : i = iOf d w := by
  obtain ⟨i₀, -, -, -, -, hu, -⟩ := kit.inc w hw
  rw [hu i hi, hu _ (iOf_spec kit hw)]

theorem lc {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) {U : Subgroup d.Γ}
    (hU : d.At U i (KOs w 2)) : Lc i (pw d.C w) U := by
  obtain ⟨i₀, -, -, -, hc, hu, -⟩ := kit.inc w hw
  exact ⟨fun h => (hi h).1, fun h g e => by rw [hu i hi]; exact hc h g e, hU.2.1, hU.2.2⟩

theorem det_i {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) {h : GLw w 2}
    (hd : h.val.det = 1) : (i h).1.val.det = 1 := by
  obtain ⟨i₀, -, -, -, -, hu, hD, -⟩ := kit.inc w hw
  rw [hu i hi]; exact hD h hd

theorem lc' {w s : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) {U : Subgroup d.Γ}
    (hU : d.At U i (KOs w 2)) (h1 : w ≠ s) (h2 : w ≠ conjPlace d.K s) : d.At (U' s (pw d.C s) U) i (KOs w 2) := by
  refine ⟨hi, fun u hu => hU.2.1 u hu.1, fun k hk => ⟨hU.2.2 k hk, ?_⟩⟩
  show pw d.C s (i k) ∈ AutomorphicRepresentationsGL.Iw (K := d.K) s 2
  rw [(hi k).2 s h1.symm (fun e => h2 (by rw [e, cPl_cPl]))]
  exact one_mem _

end kit

variable (d) in
def Op (p : Pl d.K × Fin 2) : Module.End ℂ (d.Γ → ℂ) := TT' (iOf d p.1) (p.2.val + 1)

variable (d) in
def sys (x : Submodule ℂ (d.Γ → ℂ)) (w : Pl d.K) : Fin 2 → ℂ :=
  if h : ∃ α, ∀ f ∈ x, f ∈ subgroupFixedVectors (KOs w 2) (d.ρ (iOf d w)) → EigV w 2 (d.ρ (iOf d w)) f α then h.choose else 0

theorem sys_spec (kit : AdelicUnitaryGroupFacts d) {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {f : d.Γ → ℂ}
    (hf : f ∈ x) (hK : IsInvariantUnderMaximalCompact (iOf d w) f) : EigV w 2 (d.ρ (iOf d w)) f (sys d x w) := by
  have h := kit.scal x w _ hx hw (iOf_spec kit hw)
  simp only [sys, dif_pos h]
  exact h.choose_spec f hf hK.fix

theorem eigen_sys_of_mem_of_ne_zero (kit : AdelicUnitaryGroupFacts d) {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) {V : Subgroup d.Γ} (hV : d.IsOpenCompactLevel V) {g : d.Γ → ℂ}
    (hg : g ∈ x) (hgV : g ∈ FormsOfLevel₃ d.Δ ℂ V) (h0 : g ≠ 0) : d.IsHeckeEigenform V g (sys d x) := by
  refine ⟨hV, hgV, h0, fun w i hw hA => ?_⟩
  have hc := spl hw
  have e := iOf_eq kit hc hA.1
  subst e
  exact sys_spec kit hx hc hg (lc kit hc hA.1 hA |>.invariant_of_mem_SK hgV)
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] (i : GLw w 2 →* Γ)

theorem iwahoriTrace_eq_sum (f : Γ → ℂ) : trK i f = ∑ k : IwahoriCosetSpace w, SymplecticTransfer.rt (i k.out.1) f := by
  funext x; rw [Finset.sum_apply]; rfl

theorem iwahoriTrace_sub (f g : Γ → ℂ) : trK i (f - g) = trK i f - trK i g := by
  funext x; simp [trK, Finset.sum_sub_distrib]

theorem iwahoriTrace_mem_of_translation_stable {x : Submodule ℂ (Γ → ℂ)} (hx : ∀ g, ∀ f ∈ x, SymplecticTransfer.rt g f ∈ x) {f : Γ → ℂ} (hf : f ∈ x) : trK i f ∈ x := by
  rw [iwahoriTrace_eq_sum]; exact Submodule.sum_mem _ fun k _ => hx _ _ hf

section solve
variable {X : Type} [AddCommGroup X] [Module ℂ X] {q t1 t2 c : ℂ}

theorem solve1 (hD : c * ((q + 1) ^ 2 * t2 - t1 ^ 2) = 1) (u u' : X) :
    u - (q + 1) • (c • (((q + 1) * t2) • u - t1 • u')) - t1 • (c • ((q + 1) • u' - t1 • u)) = 0 := by
  match_scalars <;> first | ring1 | linear_combination -hD

theorem solve2 (hD : c * ((q + 1) ^ 2 * t2 - t1 ^ 2) = 1) (u u' : X) :
    u' - t1 • (c • (((q + 1) * t2) • u - t1 • u')) - (q + 1) • t2 • (c • ((q + 1) • u' - t1 • u)) = 0 := by
  match_scalars <;> first | ring1 | linear_combination -hD
end solve

theorem solve_new {p : Γ →* GLw w 2} {U Δ : Subgroup Γ} (Ls : Lc i p U) {x : Submodule ℂ (Γ → ℂ)}
    (st : ∀ g, ∀ f ∈ x, SymplecticTransfer.rt g f ∈ x) {q t1 t2 c : ℂ} (hq : q = (qw w : ℂ)) (hc : c * ((q + 1) ^ 2 * t2 - t1 ^ 2) = 1)
    (e1 : ∀ y ∈ x, y ∈ FormsOfLevel₃ Δ ℂ U → TT' i 1 y = t1 • y) (e2 : ∀ y ∈ x, y ∈ FormsOfLevel₃ Δ ℂ U → TT' i 2 y = t2 • y)
    {h : Γ → ℂ} (hx' : h ∈ x) (hh : h ∈ FormsOfLevel₃ Δ ℂ (U' w p U)) :
    ∃ y ∈ x, y ∈ FormsOfLevel₃ Δ ℂ U ∧ ∃ y' ∈ x, y' ∈ FormsOfLevel₃ Δ ℂ U ∧ ∃ n ∈ x, n ∈ FormsOfLevel₃ Δ ℂ (U' w p U) ∧
      (trK i n = 0 ∧ trK i (SymplecticTransfer.rt (i (eta w)) n) = 0) ∧ h = n + y + SymplecticTransfer.rt (i (eta w)) y' := by
  subst hq
  have hu : trK i h ∈ x := iwahoriTrace_mem_of_translation_stable i st hx'
  have hu' : trK i (SymplecticTransfer.rt (i (eta w)) h) ∈ x := iwahoriTrace_mem_of_translation_stable i st (st _ _ hx')
  have su : trK i h ∈ FormsOfLevel₃ Δ ℂ U := Ls.iwahoriTrace_mem_SK hh
  have su' : trK i (SymplecticTransfer.rt (i (eta w)) h) ∈ FormsOfLevel₃ Δ ℂ U := Ls.iwahoriTrace_mem_SK (Ls.eta_mem hh)
  generalize hud : trK i h = u at *
  generalize hud' : trK i (SymplecticTransfer.rt (i (eta w)) h) = u' at *
  obtain ⟨y, hy⟩ : ∃ y, y = c • ((((qw w : ℂ) + 1) * t2) • u - t1 • u') := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = c • (((qw w : ℂ) + 1) • u' - t1 • u) := ⟨_, rfl⟩
  have yx : y ∈ x := hy ▸ x.smul_mem _ (x.sub_mem (x.smul_mem _ hu) (x.smul_mem _ hu'))
  have yx' : y' ∈ x := hy' ▸ x.smul_mem _ (x.sub_mem (x.smul_mem _ hu') (x.smul_mem _ hu))
  have ys : y ∈ FormsOfLevel₃ Δ ℂ U := hy ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ su) (Submodule.smul_mem _ _ su'))
  have ys' : y' ∈ FormsOfLevel₃ Δ ℂ U := hy' ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ su') (Submodule.smul_mem _ _ su))
  refine ⟨y, yx, ys, y', yx', ys', h - y - SymplecticTransfer.rt (i (eta w)) y', x.sub_mem (x.sub_mem hx' yx) (st _ _ yx'),
    Submodule.sub_mem _ (Submodule.sub_mem _ hh (Ls.mem_SK_iwahori_level_of_mem_SK ys)) (Ls.eta_mem (Ls.mem_SK_iwahori_level_of_mem_SK ys')), ⟨?_, ?_⟩, by abel⟩
  · rw [iwahoriTrace_sub, iwahoriTrace_sub, iwahoriTrace_eq_smul_of_invariant (Ls.invariant_of_mem_SK ys), iwahoriTrace_translate_eta (Ls.invariant_of_mem_SK ys'), e1 y' yx' ys', hud, hy, hy']
    exact solve1 hc u u'
  · show trK i (SymplecticTransfer.rt (i (eta w)) h - SymplecticTransfer.rt (i (eta w)) y - SymplecticTransfer.rt (i (eta w)) (SymplecticTransfer.rt (i (eta w)) y')) = 0
    rw [iwahoriTrace_sub, iwahoriTrace_sub, iwahoriTrace_translate_eta (Ls.invariant_of_mem_SK ys), iwahoriTrace_translate_eta_eta (Ls.invariant_of_mem_SK ys'), e1 y yx ys, e2 y' yx' ys', hud', hy, hy']
    exact solve2 hc u u'

variable {d : CMQuaternionData}

theorem new_iff {s : Pl d.K} (i : GLw s 2 →* d.Γ) (n : d.Γ → ℂ) :
    d.New i n ↔ trK i n = 0 ∧ trK i (SymplecticTransfer.rt (i (eta s)) n) = 0 := by
  have e : ∀ f : d.Γ → ℂ, d.trI i f = trK i f := finsum_translate_eq_iwahoriTrace i
  refine ⟨fun h => ⟨by rw [← e]; exact h.1, by rw [← e]; exact h.2 _ rfl⟩, fun h => ⟨by rw [e]; exact h.1, fun η hη => ?_⟩⟩
  have : η = eta s := Units.ext hη
  rw [e, this]; exact h.2

structure DD (d : CMQuaternionData) (s v : Pl d.K) (U : Subgroup d.Γ) : Prop where
  kit : AdelicUnitaryGroupFacts d
  gen : SatakeRatioForcesDetOneInvariance
  ss : SplitE d.E₀ s
  sv : SplitE d.E₀ v
  oc : d.IsOpenCompactLevel U
  As : d.At U (iOf d s) (KOs s 2)
  Av : d.At U (iOf d v) (KOs v 2)
  v1 : v ≠ s
  v2 : v ≠ conjPlace d.K s

namespace DD
variable {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U)
include D

theorem localFactorDecomposition_holds : Lc (iOf d s) (pw d.C s) U := lc D.kit (spl D.ss) (iOf_spec D.kit (spl D.ss)) D.As
theorem Lv' : Lc (iOf d v) (pw d.C v) (U' s (pw d.C s) U) :=
  lc D.kit (spl D.sv) (iOf_spec D.kit (spl D.sv)) (lc' D.kit (spl D.sv) (iOf_spec D.kit (spl D.sv)) D.Av D.v1 D.v2)

theorem cr {β : Fin 2 → ℂ} (gen : ∀ a b, β a ≠ (qw s : ℂ) * β b) :
    (((qw s : ℂ) + 1) ^ 2 * (β 0 * β 1 / qw s) - (β 0 + β 1) ^ 2)⁻¹ *
      (((qw s : ℂ) + 1) ^ 2 * (β 0 * β 1 / qw s) - (β 0 + β 1) ^ 2) = 1 := by
  have q0 : (qw s : ℂ) ≠ 0 := qw_cast_ne_zero
  refine inv_mul_cancel₀ ?_
  have e : ((qw s : ℂ) + 1) ^ 2 * (β 0 * β 1 / qw s) - (β 0 + β 1) ^ 2 =
      (β 0 - qw s * β 1) * (β 1 - qw s * β 0) / qw s := by
    field_simp; ring
  rw [e]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 (gen 0 1)) (sub_ne_zero.2 (gen 1 0))) q0

theorem dec {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) :
    (∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → levelRaisingOperator (iOf d v) g = 0) ∨
    ((∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g) ∧
      ∀ h ∈ x, h ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → ∃ y ∈ x, y ∈ FormsOfLevel₃ d.Δ ℂ U ∧ ∃ y' ∈ x, y' ∈ FormsOfLevel₃ d.Δ ℂ U ∧
        ∃ n ∈ x, n ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ∧ d.New (iOf d s) n ∧ h = n + y + SymplecticTransfer.rt (iOf d s (eta s)) y') := by
  have kit := D.kit
  have hcs := spl D.ss
  have hcv := spl D.sv
  have hiv := iOf_spec kit hcv
  have Ls := D.localFactorDecomposition_holds
  have Lv' := D.Lv'
  set i := iOf d s with hi
  by_cases H : ∃ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ∧ g ≠ 0 ∧ d.Det g
  · left
    obtain ⟨g₀, h1, h2, h3, h4⟩ := H
    have k0 := Lv'.invariant_of_mem_SK h2
    have z := eop_eq_zero_of_det_one_invariant k0 (fun x g hg => congrFun (h4 _ (det_i kit hcv hiv hg)) x)
    rw [eop_eq_smul_of_eigenvector (sys_spec kit hx hcv h1 k0)] at z
    have c0 := (smul_eq_zero.1 z).resolve_right h3
    intro g hg hgs
    rw [eop_eq_smul_of_eigenvector (sys_spec kit hx hcv hg (Lv'.invariant_of_mem_SK hgs)), c0, zero_smul]
  · right
    have hH : ∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g := fun g a b c e => H ⟨g, a, b, c, e⟩
    refine ⟨hH, fun h hx' hh => ?_⟩
    have st := hx.2.1
    have hu : trK i h ∈ x := iwahoriTrace_mem_of_translation_stable i st hx'
    have hu' : trK i (SymplecticTransfer.rt (i (eta s)) h) ∈ x := iwahoriTrace_mem_of_translation_stable i st (st _ _ hx')
    have su : trK i h ∈ FormsOfLevel₃ d.Δ ℂ U := Ls.iwahoriTrace_mem_SK hh
    have su' : trK i (SymplecticTransfer.rt (i (eta s)) h) ∈ FormsOfLevel₃ d.Δ ℂ U := Ls.iwahoriTrace_mem_SK (Ls.eta_mem hh)
    by_cases H0 : ∃ y₀ ∈ x, y₀ ∈ FormsOfLevel₃ d.Δ ℂ U ∧ y₀ ≠ 0
    · obtain ⟨y₀, a1, a2, a3⟩ := H0
      have gen := D.gen d U y₀ _ kit (eigen_sys_of_mem_of_ne_zero kit hx D.oc a1 a2 a3) (hH y₀ a1 (Ls.mem_SK_iwahori_level_of_mem_SK a2) a3) s i D.ss D.As
      obtain ⟨y, p1, p2, y', p3, p4, n, p5, p6, p7, p8⟩ := solve_new i Ls st rfl (D.cr gen)
        (fun y p1 p2 => (eig_t (sys_spec kit hx hcs p1 (Ls.invariant_of_mem_SK p2))).1)
        (fun y p1 p2 => eig_t2 (sys_spec kit hx hcs p1 (Ls.invariant_of_mem_SK p2))) hx' hh
      exact ⟨y, p1, p2, y', p3, p4, n, p5, p6, (new_iff _ _).2 p7, p8⟩
    · have z0 : ∀ y ∈ x, y ∈ FormsOfLevel₃ d.Δ ℂ U → y = 0 := fun y p1 p2 => by
        by_contra e; exact H0 ⟨y, p1, p2, e⟩
      refine ⟨0, x.zero_mem, Submodule.zero_mem _, 0, x.zero_mem, Submodule.zero_mem _, h, hx', hh,
        (new_iff _ _).2 ⟨z0 _ hu su, z0 _ hu' su'⟩, ?_⟩
      funext z; simp [SymplecticTransfer.rt]
end DD
end HilbertGaloisRepresentation.IsRamificationPair
end
end
