import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Module
open PolarisedDeformation (integralCyclotomicChar Ad)
open TotallyRealModularity.KhareWintenbergerLifts

noncomputable section
namespace TotallyRealModularity.TraceZeroAdjoint
variable {k : Type} [Field k]

lemma trace_conj_GL2 (M : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) : (M.val * X * M⁻¹.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma tr_cn' (M : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) : (M⁻¹.val * X * M.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
lemma mem_ker_traceLinearMap {X : Matrix (Fin 2) (Fin 2) k} : X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k) ↔ X.trace = 0 := by
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply]

def cn (M : GL (Fin 2) k) : M0 k ≃ₗ[k] M0 k where
  toFun X := ⟨M.val * X.1 * M⁻¹.val, mem_ker_traceLinearMap.2 ((trace_conj_GL2 M _).trans (mem_ker_traceLinearMap.1 X.2))⟩
  invFun X := ⟨M⁻¹.val * X.1 * M.val, mem_ker_traceLinearMap.2 ((tr_cn' M _).trans (mem_ker_traceLinearMap.1 X.2))⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)
  left_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
  right_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
lemma cn_coe_eq_conj (M : GL (Fin 2) k) (X : M0 k) : (cn M X).1 = M.val * X.1 * M⁻¹.val := rfl
lemma conjAction_mul₂ (M N : GL (Fin 2) k) : cn (M * N) = cn M * cn N := by
  ext1 X; apply Subtype.ext
  show (cn (M * N) X).1 = (cn M (cn N X)).1
  simp [cn_coe_eq_conj, Matrix.mul_assoc]
lemma conjAction_one₂ : cn (1 : GL (Fin 2) k) = 1 := by
  ext1 X; apply Subtype.ext
  show (cn 1 X).1 = X.1
  simp [cn_coe_eq_conj]

def TraceForm₂ (k : Type) [Field k] : M0 k →ₗ[k] M0 k →ₗ[k] k := LinearMap.mk₂ k (fun X Y => (X.1 * Y.1).trace)
  (fun X X' Y => by simp [Matrix.add_mul]) (fun c X Y => by simp)
  (fun X Y Y' => by simp [Matrix.mul_add]) (fun c X Y => by simp)
lemma traceForm_apply₃ (X Y : M0 k) : TraceForm₂ k X Y = (X.1 * Y.1).trace := rfl

lemma nd (h2 : (2 : k) ≠ 0) {X : M0 k} (h : ∀ Y : M0 k, TraceForm₂ k X Y = 0) : X = 0 := by
  apply Subtype.ext
  refine PolarisedDeformation.df3.eq_zero_of_forall_trace_mul_eq_zero fun Y => ?_
  have hY : (Y - (Y.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) k)).trace = 0 := by
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    field_simp
    ring
  have := h ⟨_, mem_ker_traceLinearMap.2 hY⟩
  rw [traceForm_apply₃] at this
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    mem_ker_traceLinearMap.1 X.2, smul_zero, sub_zero] at this
  exact this

lemma m_tr {M : Matrix (Fin 2) (Fin 2) k} (h : M * M = 1) (hd : M.det = -1) : M.trace = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two]
  have : (M 0 0 + M 1 1) ^ 2 = 0 := by grind
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

lemma rng_key {M X : Matrix (Fin 2) (Fin 2) k} (h : M * M = 1) (hd : M.det = -1) (hX : X.trace = 0) :
    X + M * X * M = (X * M).trace • M := by
  have ht := m_tr h hd
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  rw [Matrix.trace_fin_two] at ht hX
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> grind

lemma fr3 : finrank k (M0 k) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) k k)
  have hs : LinearMap.range (Matrix.traceLinearMap (Fin 2) k k) = ⊤ := LinearMap.range_eq_top.2 fun x =>
    ⟨Matrix.single 0 0 x, by simp [Matrix.traceLinearMap_apply]⟩
  have h4 : finrank k (Matrix (Fin 2) (Fin 2) k) = 4 := by simp [Module.finrank_matrix]
  rw [hs, finrank_top, h4, finrank_self] at h
  show finrank k (LinearMap.ker _) = 3
  omega

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

open Classical in
def residualRepFiniteField (hE : FiniteDimensional ℚ_[l] E) (ho : Over E (Gal F) ρb) : Rep 2 (PolarisedDeformation.df3.kF E hE) := fun g =>
  if hg : g ∈ Gal F then
    ⟨Matrix.of fun i j => ⟨(ρb g).val i j, ho.2.2 g hg i j⟩,
     Matrix.of fun i j => ⟨(ρb g⁻¹).val i j, ho.2.2 _ ((Gal F).inv_mem hg) i j⟩,
     PolarisedDeformation.df3.sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g).val * (ρb g⁻¹).val = 1
       rw [← Units.val_mul, ← ho.1 _ hg _ ((Gal F).inv_mem hg), mul_inv_cancel, ho.1.one]; rfl),
     PolarisedDeformation.df3.sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g⁻¹).val * (ρb g).val = 1
       rw [← Units.val_mul, ← ho.1 _ ((Gal F).inv_mem hg) _ hg, inv_mul_cancel, ho.1.one]; rfl)⟩
  else 1

theorem ad_ne (hE : FiniteDimensional ℚ_[l] E) (ho : Over E (Gal F) ρb) : Nonempty (Ad E F F ρb) := by
  classical
  let K := PolarisedDeformation.df3.kF E hE
  let ρ : Rep 2 K := residualRepFiniteField hE ho
  have hρ : ∀ g ∈ Gal F, push K.subtype ρ g = ρb g := fun g hg => by
    apply Units.ext
    simp only [push, ρ, residualRepFiniteField, dif_pos hg]
    rfl
  let e : G → K := fun g => ⟨rs E (integralCyclotomicChar E g), RingHom.mem_range.2 ⟨_, rfl⟩⟩
  have hne : ∀ g, e g ≠ 0 := fun g h => by
    have h0 : rs E (integralCyclotomicChar E g) = 0 := congrArg Subtype.val h
    have h1 : rs E (integralCyclotomicChar E g) * rs E (integralCyclotomicChar E g⁻¹) = 1 := by
      rw [← map_mul, ← PolarisedDeformation.df3.integralCyclotomicChar_mul, mul_inv_cancel, PolarisedDeformation.df3.integralCyclotomicChar_one, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let ad : G → Matrix (Fin 2) (Fin 2) K ≃ₗ[K] Matrix (Fin 2) (Fin 2) K := fun g => PolarisedDeformation.df3.conjugation₂ (ρ g)
  exact ⟨{
    k := K
    ι := K.subtype
    rng := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    ρ := ρ
    ρ_eq := hρ
    e := e
    e_eq := fun g => rfl
    ad := ad
    ad' := fun g => (ad g).trans (LinearEquiv.smulOfNeZero K _ (e g) (hne g))
    B := LinearMap.mk₂ K (fun X Y => (X * Y).trace)
      (fun X X' Y => by rw [Matrix.add_mul, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
      (fun X Y Y' => by rw [Matrix.mul_add, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])
    B_eq := fun _ _ => rfl
    inn := fun g hg X => rfl
    out := fun s hs hsL => absurd hs hsL
    tw := fun g _ X => rfl }⟩

variable (D : Ad E F F ρb)
def aD : G → M0 D.k ≃ₗ[D.k] M0 D.k := fun g => cn (D.ρ g)
def aD' : G → M0 D.k ≃ₗ[D.k] M0 D.k := fun g => (aD D g).trans (LinearEquiv.smulOfNeZero D.k _ (D.e g) (PolarisedDeformation.df3.e_ne D g))
lemma aD'_apply (g : G) (X : M0 D.k) : aD' D g X = D.e g • aD D g X := rfl

variable (h : KhareWintenbergerLifts.ResidualDeformationData F T E ρb)
include h

omit h in
lemma e_conj {c : G} (cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : D.e c = -1 := by
  have hl : (l : D.k) = 0 := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  have h1 : 1 ≤ l := (Fact.out : l.Prime).one_le
  rw [PolarisedDeformation.df3.e_cyc D (g := c) (n := l - 1) (fun z hz => ?_), Nat.cast_sub h1, hl, Nat.cast_one, zero_sub]
  obtain ⟨φ, hφ⟩ := cc
  apply φ.injective
  have hp : φ z ^ l = 1 := by rw [← map_pow, hz, map_one]
  have n1 : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hp (Fact.out : l.Prime).ne_zero
  rw [hφ, map_pow, ← Complex.inv_eq_conj n1]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', Nat.sub_add_cancel h1, hp]

end TotallyRealModularity.TraceZeroAdjoint
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A Module IsLocalRing TrivSqZeroExt PolarisedDeformation.df4
open PolarisedDeformation (integralCyclotomicChar Ad One Cls AreUniversalLocalLifts loI lam)
open TotallyRealModularity.KhareWintenbergerLifts

noncomputable section
namespace TotallyRealModularity.TraceZeroAdjoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {D : Ad E F F ρb} [Finite D.k]

omit [Finite D.k] in
lemma dualNumber_snd_mul (p q : DualNumber D.k) : snd (p * q) = fst p * snd q + fst q * snd p := by
  rw [TrivSqZeroExt.snd_mul]; simp [mul_comm]

lemma agree {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {C : CompleteNoetherianLocalAlgebra E} (f : ∀ P, (Rv P).R →ₐ[OE E] C.R) {g : ℕ} (x : Fin g → C.R)
    (hm : maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C)
    (φ φ' : C.R →ₐ[OE E] (DualNumberObject D).R) (h1 : ∀ P m, snd (φ (f P m)) = 0) (h2 : ∀ P m, snd (φ' (f P m)) = 0)
    (hx : ∀ i, snd (φ (x i)) = snd (φ' (x i))) : φ = φ' := by
  have f1 : ∀ (u : C.R →ₐ[OE E] (DualNumberObject D).R) y, fst (u y) = res D C y := fun u y =>
    (res_dualNumberObject D _).symm.trans (res_map D u y)
  have sm : ∀ (u : C.R →ₐ[OE E] (DualNumberObject D).R) c y, snd (u (c * y)) = res D C c * snd (u y) + res D C y * snd (u c) :=
    fun u c y => by
      rw [map_mul, ← f1 u c, ← f1 u y]; exact dualNumber_snd_mul _ _
  let I : Ideal C.R :=
    { carrier := {y | res D C y = 0 ∧ snd (φ y) = snd (φ' y)}
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by
        rw [map_add, map_add]
        exact (snd_add _ _).trans ((congrArg₂ (· + ·) ha.2 hb.2).trans (snd_add _ _).symm)⟩
      zero_mem' := ⟨map_zero _, by rw [map_zero, map_zero]⟩
      smul_mem' := fun c y hy => ⟨by rw [smul_eq_mul, map_mul, hy.1, mul_zero], by
        rw [smul_eq_mul, sm, sm, hy.1, hy.2, zero_mul, zero_mul]⟩ }
  have hle : maximalIdeal C.R ≤ I := by
    conv_lhs => rw [hm]
    refine sup_le (sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun m hm' =>
      ⟨(res_zero D).2 (map_max (f P) hm'), by rw [h1, h2]⟩) ((Ideal.span_le).2 ?_)) ((Ideal.span_le).2 ?_)
    · rintro _ ⟨i, rfl⟩
      refine ⟨(res_zero D).2 ?_, hx i⟩
      rw [hm]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    · rintro _ ⟨o, ho, rfl⟩
      exact ⟨(res_zero D).2 (C.lam o ho), by rw [AlgHom.commutes, AlgHom.commutes]⟩
  refine AlgHom.ext fun y => TrivSqZeroExt.ext ((f1 φ y).trans (f1 φ' y).symm) ?_
  obtain ⟨o, ho⟩ := C.res y
  have e := (hle ho).2
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes] at e
  have e' := (snd_sub _ _).symm.trans (e.trans (snd_sub _ _))
  exact sub_left_injective e'

lemma dn_det {k : Type} [Field k] (x y u v : k) (h : x + y = 0) :
    (1 + inr x : DualNumber k) * (1 + inr y : DualNumber k) - (inr u : DualNumber k) * (inr v : DualNumber k) = 1 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_sub, fst_mul, fst_add, fst_one, fst_inr]; ring
  · simp only [snd_sub, snd_mul, snd_add, snd_one, snd_inr, fst_add, fst_one, fst_inr]
    simpa [add_comm] using h
def iD (D : Ad E F F ρb) [Finite D.k] (x : D.k) : (DualNumberObject D).R := (inr x : DualNumber D.k)
lemma I0_det {X : Matrix (Fin 2) (Fin 2) D.k} (hX : X.trace = 0) : (I0 D X).val.det = 1 := by
  have hk : ∀ i j, (I0 D X).val i j = (1 : Matrix (Fin 2) (Fin 2) (DualNumberObject D).R) i j + iD D (X i j) :=
    fun i j => rfl
  rw [Matrix.trace_fin_two] at hX
  rw [Matrix.det_fin_two, hk, hk, hk, hk]
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, zero_add]
  exact dn_det _ _ _ _ hX

open Classical in
def cb (z : (Gal F → M0 D.k) × (T → M0 D.k)) (g : G) : Matrix (Fin 2) (Fin 2) D.k :=
  if hg : g ∈ Gal F then (z.1 ⟨g, hg⟩).1 else 0
lemma cochain_apply_of_mem (z : (Gal F → M0 D.k) × (T → M0 D.k)) {g : G} (hg : g ∈ Gal F) : cb z g = (z.1 ⟨g, hg⟩).1 := dif_pos hg
def sg (z : (Gal F → M0 D.k) × (T → M0 D.k)) : Rep 2 (DualNumberObject D).R := fun g => I0 D (cb z g) * ρ0 D g
def gp (z : (Gal F → M0 D.k) × (T → M0 D.k)) (t : T → D.k) (P : T) : GL (Fin 2) (DualNumberObject D).R :=
  I0 D ((z.2 P).1 + t P • 1)

variable {a : G → M0 D.k ≃ₗ[D.k] M0 D.k} {z : (Gal F → M0 D.k) × (T → M0 D.k)}

lemma ad_a (hA : IsAd D a) {g : G} (hg : g ∈ Gal F) (X : M0 D.k) : D.ad g X.1 = (a g X).1 := by
  rw [D.inn g hg, hA g hg]

lemma cj_gp_sg_eq_of_mem_loc (hA : IsAd D a) (hz : z ∈ PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0) (t : T → D.k) (P : T) {g : G}
    (hg : g ∈ loc F P.1) : cj (gp z t P) (sg z) g = ρ0 D g := by
  refine (loc_iff hg.2 (X := cb z g) rfl).2 ?_
  have e := hz.2.1 P ⟨g, hg.2⟩ hg.1
  rw [cochain_apply_of_mem z hg.2, e, map_add, LinearEquiv.map_smul, ad_one hg.2, ad_a hA hg.2]
  simp

end TotallyRealModularity.TraceZeroAdjoint
end
end
