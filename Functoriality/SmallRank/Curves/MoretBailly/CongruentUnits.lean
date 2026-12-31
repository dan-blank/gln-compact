import Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MoretBaillyTheory.HeckeCharacterFromIdealChar
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F
open AdelicSymplecticBasics (toV Fv)
variable {K : Type} [Field K] [NumberField K] {M : 𝓞 K}

theorem norm_eq_residueCard_zpow_neg_order {v : RamanujanSelberg.Pl K} (a : (Fv K v)ˣ) : ‖a.val‖ = SymplecticTransfer.qv v ^ (-od a) := SymplecticTransfer.norm_of_val v (completion_valued_eq_exp_neg_ord₂ a)
theorem order_eq_of_norm_eq {v : RamanujanSelberg.Pl K} {a : (Fv K v)ˣ} {n : ℤ} (h : ‖a.val‖ = SymplecticTransfer.qv v ^ (-n)) : od a = n := by
  rw [norm_eq_residueCard_zpow_neg_order] at h
  exact neg_injective (zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' h)
theorem finite_od_evI_ne_zero (a : IdeleGroup₃ K) : {v : RamanujanSelberg.Pl K | od (evI v a) ≠ 0}.Finite :=
  (finite_mulSupport_norm_ev a.2).subset fun v hv c => hv (order_eq_of_norm_eq (a := evI v a) (by rw [neg_zero, zpow_zero]; exact c))
theorem b_fin (b : RamanujanSelberg.Pl K → ℂˣ) (a : IdeleGroup₃ K) : (Function.mulSupport fun v => b v ^ od (evI v a)).Finite :=
  (finite_od_evI_ne_zero a).subset fun v hv c => hv (by simp [c])

def cF (b : RamanujanSelberg.Pl K → ℂˣ) : IdeleGroup₃ K →* ℂˣ := MonoidHom.mk' (fun a => ∏ᶠ v, b v ^ od (evI v a)) fun x y => by
  rw [← finprod_mul_distrib (b_fin b x) (b_fin b y)]
  simp only [map_mul, completion_ord_mul, zpow_add]
theorem cF_eq_finprod (b : RamanujanSelberg.Pl K → ℂˣ) (a) : cF b a = ∏ᶠ v, b v ^ od (evI v a) := rfl
theorem cF_eq_one_of_mem_units (b : RamanujanSelberg.Pl K → ℂˣ) {a : IdeleGroup₃ K} (h : a.2 ∈ IntegralFiniteAdeleUnits K) : cF b a = 1 :=
  finprod_eq_one_of_forall_eq_one fun v => by
    rw [order_eq_of_norm_eq (a := evI v a) (n := 0) (by rw [neg_zero, zpow_zero]; exact mem_integralFiniteAdeleUnits_iff.1 h v), zpow_zero]
theorem continuous_auxIdeleCharacter (b : RamanujanSelberg.Pl K → ℂˣ) : Continuous (cF b) := continuous_of_continuousAt_one _
  (continuousAt_const.congr (Filter.mem_of_superset ((isOpen_integralFiniteAdeleUnits.preimage continuous_snd).mem_nhds (one_mem (IntegralFiniteAdeleUnits K)))
    fun _ h => (cF_eq_one_of_mem_units b h).symm))
theorem cF_jI_eq_zpow (b : RamanujanSelberg.Pl K → ℂˣ) (v) (x : (Fv K v)ˣ) : cF b (localIdeleEmbedding₂ v x) = b v ^ od x := by
  rw [cF_eq_finprod, finprod_eq_single _ v fun w h => by
    rw [show evI w (localIdeleEmbedding₂ v x) = 1 from Units.ext (ev_update_ne h 1 _)]; simp [od]]
  rw [show evI v (localIdeleEmbedding₂ v x) = x from Units.ext (ev_update_self v 1 _)]
end MoretBaillyTheory.HeckeCharacterFromIdealChar
end
end
