import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Functoriality.SmallRank.PadicGroups.LocalSections.WeilRepresentationSmoothness
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
open Classical in
def sg {G : Type} [One G] (z : G) : ℂ := if z = 1 then 1 else -1
theorem kernelSign_mul_self {G : Type} [One G] (z : G) : sg z * sg z = 1 := by unfold sg; split_ifs <;> simp
@[simp] theorem kernelSign_one {G : Type} [One G] : sg (1 : G) = 1 := if_pos rfl
theorem odd_apply_mul_eq_kernelSign_smul {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] {zz z : G} {g : G → X}
    (hg : ∀ x, g (zz * x) = -g x) (hz : z = 1 ∨ z = zz) (x) : g (z * x) = sg z • g x := by
  unfold sg; split_ifs with h
  · simp [h]
  · rw [hz.resolve_left h, hg]; simp
theorem exists_S1 (n : ℕ) : ∃ Φ : SchwartzMap (Fin n → ℝ) ℂ, Φ 0 = 1 := by
  let b : ContDiffBump (0 : Fin n → ℝ) := default
  refine ⟨HasCompactSupport.toSchwartzMap (f := fun x => (b x : ℂ))
    (b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp))
    (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_⟩
  show ((b 0 : ℝ) : ℂ) = 1
  rw [b.one_of_mem_closedBall (by simp [b.rIn_pos.le])]; simp
def S1 (n : ℕ) : SchwartzMap (Fin n → ℝ) ℂ := (exists_S1 n).choose
section re
variable {n : ℕ} {α : ℝ} (N : MpR n α)
def θr (x : N.G) : ℂ := N.ω x (S1 n) 0
theorem ωr_mul (x y : N.G) (Φ) : N.ω (x * y) Φ = N.ω x (N.ω y Φ) := by rw [map_mul]; rfl
theorem θr_one : θr N 1 = 1 := by simp [θr, S1, (exists_S1 n).choose_spec]
theorem realTheta_center_mul (x) : θr N (N.zz * x) = -θr N x := by simp [θr, ωr_mul, N.weilRep_central_eq_neg]
end re
section fin
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
def θf (x : N.G) : ℂ := (N.ω x (LA.oS n v)).1 0
theorem θf_one : θf N 1 = 1 := by simp [θf, LA.oS_apply_zero]
theorem finiteTheta_center_mul (x) : θf N (N.zz * x) = -θf N x := by simp [θf, LA.ω_mul, N.weilRep_central_eq_neg]
theorem θf_s (h : OddUnram v χ) (k) : θf N (N.s k) = 1 := by
  rw [θf, (N.good h).2.2.2 k _ LA.oS_val_eq_oneO, LA.oS_apply_zero]
end fin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
def eR (y : C.G) : ℂ := (∏ w, sg (y.1 w)) * ∏ v, sg (y.2 v)
def eF (y : Ghf M) : ℂ := ∏ᶠ v, sg (y.1.2 v)
theorem finiteCover_proj_component (y : Ghf M) (v) : (M v).pr (y.1.2 v) = spMap (finiteAdeleEval v) y.1.1 := (mem_Ghf.1 y.2).1 v
theorem Ghf_ae (y : Ghf M) : ∀ᶠ v in cofinite, ∃ k, y.1.2 v = (M v).s k := (mem_Ghf.1 y.2).2
theorem Ghf_ext {x y : Ghf M} (h : ∀ v, x.1.2 v = y.1.2 v) : x = y :=
  Subtype.ext (Prod.ext (finiteAdelicSp_ext fun v => by rw [← finiteCover_proj_component, ← finiteCover_proj_component, h]) (funext h))
theorem eventually_finiteCover_component_eq_one {z : Ghf M} (hz : z.1.1 = 1) : ∀ᶠ v in cofinite, z.1.2 v = 1 :=
  (Ghf_ae z).mono fun v ⟨k, h⟩ => by
    have := finiteCover_proj_component z v
    rw [h, Mp.projSection, hz, spMap_one] at this
    rw [h, show k = 1 from Subtype.ext this, map_one]
theorem ker_F {z : Ghf M} (hz : z.1.1 = 1) (v) : z.1.2 v = 1 ∨ z.1.2 v = (M v).zz :=
  ((M v).ker _).1 (by rw [finiteCover_proj_component, hz, spMap_one])
theorem eR_mul_self_eq_one (y : C.G) : eR y * eR y = 1 := by
  rw [eR, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; simp [kernelSign_mul_self]
theorem eF_mul_self_eq_one (y : Ghf M) : eF y * eF y = 1 :=
  fp_ind (fun c => c * c = 1) (by simp) (fun a b h h' => by rw [mul_mul_mul_comm, h, h', one_mul]) fun _ => kernelSign_mul_self _
@[simp] theorem semilocalSign_one : eR (1 : C.G) = 1 := by simp [eR]
@[simp] theorem finiteSign_one : eF (1 : Ghf M) = 1 := by simp [eF]
theorem prodF_odd {g : ∀ v, (M v).G → ℂ} (hg : ∀ v x, g v ((M v).zz * x) = -g v x) {z x : Ghf M}
    (hz : z.1.1 = 1) (hx : ∀ᶠ v in cofinite, g v (x.1.2 v) = 1) :
    ∏ᶠ v, g v ((z * x).1.2 v) = eF z * ∏ᶠ v, g v (x.1.2 v) := by
  rw [eF, ← fp_mul ((eventually_finiteCover_component_eq_one hz).mono fun v h => by rw [h, kernelSign_one]) hx]
  exact finprod_congr fun v => odd_apply_mul_eq_kernelSign_smul (hg v) (ker_F hz v) _
theorem prod_odd_kernel_mul {g : ∀ w, (C.re w).G → ℂ} {g' : ∀ v, (C.fin v).G → ℂ} (hg : ∀ v x, g v ((C.re v).zz * x) = -g v x)
    (hg' : ∀ v x, g' v ((C.fin v).zz * x) = -g' v x) {z : C.G} (hz : C.pr z = 1) (x : C.G) :
    (∏ w, g w ((z * x).1 w)) * ∏ v, g' v ((z * x).2 v) = eR z * ((∏ w, g w (x.1 w)) * ∏ v, g' v (x.2 v)) := by
  rw [eR, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => odd_apply_mul_eq_kernelSign_smul (hg w) (((C.re w).ker _).1 (congrFun (congrArg Prod.fst hz) w)) _
  · exact Finset.prod_congr rfl fun w _ => odd_apply_mul_eq_kernelSign_smul (hg' w) (((C.fin w).ker _).1 (congrFun (congrArg Prod.snd hz) w)) _
def ΘR (y : C.G) : ℂ := (∏ w, θr (C.re w) (y.1 w)) * ∏ v, θf (C.fin v) (y.2 v)
def ΘF (y : Ghf M) : ℂ := ∏ᶠ v, θf (M v) (y.1.2 v)
def Θ (x : AdelicMetaplecticGroup C M) : ℂ := ΘR x.1 * ΘF x.2
theorem θf_ae (y : Ghf M) : ∀ᶠ v in cofinite, θf (M v) (y.1.2 v) = 1 := by
  filter_upwards [ae_good ψ, Ghf_ae y] with v h ⟨k, e⟩
  rw [e, θf_s _ h]
@[simp] theorem ΘR_one : ΘR (1 : C.G) = 1 := by simp [ΘR, θr_one, θf_one]
@[simp] theorem ΘF_one : ΘF (1 : Ghf M) = 1 := by simp [ΘF, θf_one]
@[simp] theorem Θ_one : Θ (1 : AdelicMetaplecticGroup C M) = 1 := by simp [Θ]
def Gen {X : Type} [SMul ℂ X] (f : AdelicMetaplecticGroup C M → X) : Prop :=
  ∀ z x, prH C M z = 1 → f (z * x) = (eR z.1 * eF z.2) • f x
theorem GenFn.gen {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) : Gen f := fun z x hz => h.1 z _ x ⟨hz, rfl⟩
theorem Gen.isZ {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (z e x) (hz : IsKernelSign C M z e) : f (z * x) = e * f x := by
  rw [hz.2]; exact h z x hz.1
theorem Θ_gen : Gen (Θ : AdelicMetaplecticGroup C M → ℂ) := fun z x hz => by
  have a := prod_odd_kernel_mul (fun w => realTheta_center_mul (C.re w)) (fun v => finiteTheta_center_mul (C.fin v)) (congrArg Prod.fst hz) x.1
  have b := prodF_odd (fun v => finiteTheta_center_mul (M v)) (congrArg Prod.snd hz) (θf_ae x.2)
  show ΘR (z.1 * x.1) * ΘF (z.2 * x.2) = _
  rw [ΘR, ΘF, a, b, smul_eq_mul, mul_mul_mul_comm]; rfl
theorem Gen.cross {X : Type} [MulAction ℂ X] {f : AdelicMetaplecticGroup C M → X} (h : Gen f) {x y : AdelicMetaplecticGroup C M} {c : ℂ}
    (hp : prH C M x = prH C M y) (hc : Θ x = c * Θ y) (h0 : Θ y ≠ 0) :
    c * c = 1 ∧ ∀ t, f (x * t) = c • f (y * t) := by
  have hz : prH C M (x * y⁻¹) = 1 := by rw [metaplecticProjection_mul, metaplecticProjection_inv, hp, mul_inv_cancel]
  have e := Θ_gen _ y hz
  rw [inv_mul_cancel_right, hc, smul_eq_mul] at e
  have e := mul_right_cancel₀ h0 e
  refine ⟨by rw [e, mul_mul_mul_comm, eR_mul_self_eq_one, eF_mul_self_eq_one, one_mul], fun t => ?_⟩
  rw [e, ← h _ _ hz]; simp [mul_assoc]
theorem Gen.mul_eq {f g : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) (h' : Gen g) {x y : AdelicMetaplecticGroup C M} (hp : prH C M x = prH C M y) :
    f x * g x = f y * g y := by
  have hz : prH C M (x * y⁻¹) = 1 := by rw [metaplecticProjection_mul, metaplecticProjection_inv, hp, mul_inv_cancel]
  have a := h _ y hz
  have b := h' _ y hz
  rw [inv_mul_cancel_right, smul_eq_mul] at a b
  rw [a, b, mul_mul_mul_comm, mul_mul_mul_comm (eR _), eR_mul_self_eq_one, eF_mul_self_eq_one, one_mul, one_mul]
theorem Gen.norm_eq {f : AdelicMetaplecticGroup C M → ℂ} (h : Gen f) {x y : AdelicMetaplecticGroup C M} (hp : prH C M x = prH C M y) :
    ‖f x‖ = ‖f y‖ := by
  have := congrArg norm (h.mul_eq h hp)
  rw [norm_mul, norm_mul] at this
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 this
def mF (M : Mps ψ n) (a : FiniteAdelicGL₅ F S0 n) : Ghf M := ⟨(mS a, fun v => (M v).mt (GeneralLinearGroup.map (finiteAdeleEval v) a)),
  mem_Ghf.2 ⟨fun v => by rw [Mp.proj_auxMap_eq, spMap_siegelLevi],
    ((ae_good ψ).and (eventually_map_finiteAdeleEval_mem_integralGL a)).mono fun v h => exists_eq_of_mem_integralGL_of_oddUnramified (M v) h.1 h.2⟩⟩
def ad (r : ℝ) (a : AdelicGL F S0 (Fin n)) : ℂ := (abDet a ^ r : ℝ)
@[simp] theorem ad_one (r) : ad r (1 : AdelicGL F S0 (Fin n)) = 1 := by simp [ad, abDet_one]
end SymplecticTransfer.E4
