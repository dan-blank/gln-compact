import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Functoriality.SmallRank.LFunctions.NonVanishing.AsaiFactor
import Functoriality.SmallRank.AutomorphicForms.TensorProducts.SegmentLemmas
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ShiftZeroMember
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.UnitarityOfLifts (od poleOrder_eq_zero_of_re_ne_one uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {k : Fld} [NumberField k]
theorem eval_B (hG : Glob) (hE : LocalExponentBounds) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (hs : ∀ π ∈ A, ((uu π).loc v).Sph) {m : ℕ} (β : Fin m → ℂ) (s : ℂ) :
    (eulerPolynomial₂ (tens (satI A v) (ms β))).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) =
      ∏ i : A.toEnumFinset, RankinSelbergTheory.eul (sa hG (U i.1.1) v) β ((SymplecticTransfer.qv v : ℂ) ^ (-(s + yy i.1.1))) := by
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith [BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v])
  have e3 : eulerPolynomial₂ (tens (satI A v) (ms β)) = (A.map fun π => eulerPolynomial₂ (tens (sat (π.f.loc v)) (ms β))).prod := by
    have := BaseChangeAndInduction.UnitarityOfLifts.eulerPoly_tensor_bind A ({()} : Multiset Unit) (fun π => sat (π.f.loc v)) (fun _ => ms β)
    simpa [satI] using this
  rw [e3, Polynomial.eval_multiset_prod, Multiset.map_map, ← BaseChangeAndInduction.UnitarityOfLifts.enum_prod A]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hs _ (Multiset.mem_of_mem_toEnumFinset i.2)
  have e1 : sat ((uu i.1.1).loc v) = ms (sa hG (U i.1.1) v) := (sa_spec hG (U i.1.1) v hi).2
  have e4 : ∀ t : Multiset ℂ, t = t.map (· * (1 : ℂ)) := fun t => by
    rw [show (fun x : ℂ => x * 1) = id from funext mul_one, Multiset.map_id]
  simp only [Function.comp]
  rw [(BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation hG hE _ v hi).2, e4 (ms β), BaseChangeAndInduction.UnitarityOfLifts.tens_map_eval, e1, BaseChangeAndInduction.UnitarityOfLifts.eval_tens, mul_one, ← Complex.cpow_add _ _ q0]
  congr 2
  ring
theorem tens_one (t : Multiset ℂ) : tens t (ms (fun _ : Fin 1 => (1 : ℂ))) = t := by
  simp only [tens, ms]
  simp
  exact (Multiset.bind_singleton t id).trans (Multiset.map_id t)
theorem satake_singleton_eq_local_component (π : CF k) (v : AutomorphicTensorProduct.Pl k) : satI ({π} : Isob k) v = sat (π.f.loc v) := by simp [satI]
set_option maxHeartbeats 1000000 in
theorem pole_zero (I : In) (ρ : CF k) (uρ : ρ.f.Unitary) {B : Isob k} (W : IsWeakTensorProduct₂ {ρ} {cf ρ.f.dual ρ.2} B) : ∃ σ ∈ B, yy σ = 0 := by
  by_contra hne
  push Not at hne
  have hG := I.glob
  have hE := I.exp
  have hP := I.part
  let ρ' : CF k := cf ρ.f.dual ρ.2
  have gB : ∀ᶠ w in cofinite, ∀ π ∈ B, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset B.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have G := W.and ((BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG ρ).and gB)
  have fin := Filter.eventually_cofinite.1 G
  let S : Finset (AutomorphicTensorProduct.Pl k) := fin.toFinset
  have hS : ∀ v ∉ S, satI B v = tens (satI {ρ} v) (satI {ρ'} v) ∧ (ρ.f.loc v).Sph ∧ ∀ π ∈ B, ((uu π).loc v).Sph := fun v hv => by
    by_contra h
    exact hv (fin.mem_toFinset.2 h)
  have dS : ∀ v ∉ S, (ρ'.f.loc v).Sph := fun v hv => (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG hE ρ.f ρ.2 uρ v (hS v hv).2.1).1
  have sα : RankinSelbergTheory.Sat ρ.f S (sa hG ρ) := fun w hw => (sa_spec hG ρ w (hS w hw).2.1).1
  have sβ : RankinSelbergTheory.Sat ρ'.f S (sa hG ρ') := fun w hw => (sa_spec hG ρ' w (dS w hw)).1
  have mB : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w ((hS w hw).2.2 _ (mB i))).1
  have s1 : RankinSelbergTheory.Sat (Hecke.one k).cusp S (fun _ _ => 1) := fun v _ => one_hecke I.glob v
  obtain ⟨F₀, R₀, dF₀, dR₀, nR₀, nF₀, pR₀, H₀⟩ := partial_lFunction_eq_entire_quotient hP ρ.f ρ'.f S _ _ ρ.2 ρ.2 uρ uρ.dual sα sβ ((1 : ℝ) : ℂ)
  have o₀ : od ρ.f ρ'.f ((1 : ℝ) : ℂ) = 1 := by
    rw [od, if_pos]
    refine ⟨by simp, ⟨rfl, ?_⟩⟩
    simp [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero, ρ']
  rw [o₀] at H₀
  let a : B.toEnumFinset → ℂ := fun p => ((yy p.1.1 : ℝ) : ℂ)
  choose F R dF dR nR nF pR H using fun p : B.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu p.1.1) (Hecke.one k).cusp S _ _ p.1.1.2 one_pos (unitaryNormalisation_unitary _) one_unit (sA p) s1 (((1 : ℝ) : ℂ) + a p)
  have o : ∀ p, od (uu p.1.1) (Hecke.one k).cusp (((1 : ℝ) : ℂ) + a p) = 0 := fun p =>
    poleOrder_eq_zero_of_re_ne_one _ _ _ (by simpa [a] using hne _ (mB p))
  simp only [o, pow_zero, one_mul] at H
  let T : ℝ := 1 + ∑ p : B.toEnumFinset, |yy p.1.1|
  let P : ℂ → ℂ := fun z => F₀ z * ∏ p, R p (z + a p)
  let Q : ℂ → ℂ := fun z => (z - ((1 : ℝ) : ℂ)) * R₀ z * ∏ p, F p (z + a p)
  have key : ∀ z : ℂ, T < z.re → P z = Q z := fun z hz => by
    have hb : ∀ p : B.toEnumFinset, |yy p.1.1| ≤ ∑ p : B.toEnumFinset, |yy p.1.1| := fun p =>
      Finset.single_le_sum (f := fun p : B.toEnumFinset => |yy p.1.1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    have t0 : 0 ≤ ∑ p : B.toEnumFinset, |yy p.1.1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hz1 : 1 < z.re := by simp only [T] at hz; linarith
    have ha : ∀ p, 1 < (z + a p).re := fun p => by
      have := neg_abs_le (yy p.1.1)
      have h2 := hb p
      simp only [T] at hz
      simp only [a, Complex.add_re, Complex.ofReal_re]
      linarith
    have L := hasProd_prod (s := Finset.univ) fun p _ => H p _ (ha p)
    have L0 := H₀ z hz1
    have E : (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1) v.1) (fun _ : Fin 1 => 1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(z + a p))))⁻¹) =
        fun v : {v // v ∉ S} => (RankinSelbergTheory.eul (sa hG ρ v.1) (sa hG ρ' v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ := by
      funext v
      have h := hS v.1 v.2
      have e := eval_B hG hE B v.1 h.2.2 (fun _ : Fin 1 => (1 : ℂ)) z
      rw [tens_one, h.1, satake_singleton_eq_local_component, satake_singleton_eq_local_component, (sa_spec hG ρ v.1 h.2.1).2, (sa_spec hG ρ' v.1 (dS v.1 v.2)).2, BaseChangeAndInduction.UnitarityOfLifts.eval_tens] at e
      rw [Finset.prod_inv_distrib, e]
    have L' : HasProd (fun v : {v // v ∉ S} => ∏ p : B.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U p.1.1) v.1) (fun _ : Fin 1 => 1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(z + a p))))⁻¹) _ := L
    rw [E] at L'
    have u := L'.unique L0
    have zR : (∏ p, R p (z + a p)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => pR p _ (ha p)
    have z1 : z - ((1 : ℝ) : ℂ) ≠ 0 := fun e => by
      have := congrArg Complex.re e
      simp at this
      linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff zR (mul_ne_zero (pow_ne_zero _ z1) (pR₀ z hz1))] at u
    simp only [P, Q]
    rw [pow_one] at u
    linear_combination -u
  have dP : Differentiable ℂ P := dF₀.mul (Differentiable.fun_finsetProd fun p _ => (dR p).comp (differentiable_id.add_const _))
  have dQ : Differentiable ℂ Q := ((differentiable_id.sub_const _).mul dR₀).mul
    (Differentiable.fun_finsetProd fun p _ => (dF p).comp (differentiable_id.add_const _))
  have e : P = Q := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((T + 1 : ℝ) : ℂ)) (fun z _ => dP.analyticAt z) (fun z _ => dQ.analyticAt z) ?_
    have : {z : ℂ | T < z.re} ∈ 𝓝 (((T + 1 : ℝ) : ℂ)) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.mem_of_superset this fun z hz => key z hz
  have e1 := congrFun e ((1 : ℝ) : ℂ)
  simp only [P, Q, sub_self, zero_mul] at e1
  exact (mul_ne_zero (nF₀ (by simp)) (Finset.prod_ne_zero_iff.2 fun p _ => nR p)) e1
end CyclicBaseChange.ShiftZeroMember
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ShiftZeroMember
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ex ex_supp)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx nx_twc_eq_add unramifiedTwistClass)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U NormalisedDualForm unitaryNormalisation_unitary f_eq)
section loc
variable {x : Pt}
def wt (p : Cl x × ℕ) : ℝ := dm p.1 * (p.2 + 1)
theorem hg_eq (θ : ℝ) (M : Multiset (Cl x × ℕ)) : hg θ M = (M.map fun p => wt p * max (nx p.1 - θ) 0).sum := rfl
theorem hg_bind {ι : Type*} (θ : ℝ) (s : Multiset ι) (f : ι → Multiset (Cl x × ℕ)) :
    hg θ (s.bind f) = (s.map fun i => hg θ (f i)).sum := by
  simp only [hg, Multiset.map_bind, Multiset.sum_bind]
theorem sum_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
theorem sum_range_sub_half_eq_zero (m : ℕ) : ∑ i ∈ Finset.range (m + 1), ((i : ℝ) - m / 2) = 0 := by
  rw [Finset.sum_sub_distrib, sum_id]; simp; ring
theorem str_t (p : Cl x × ℕ) : str p = (Finset.range (p.2 + 1)).val.map fun i : ℕ => unramifiedTwistClass p.1 ((i : ℝ) - p.2 / 2) := by
  rw [str]
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [← tw_re]; push_cast; rfl
theorem ex_mul {c : Cl x} (h : 0 < dm c) : ex c = dm c * nx c := by
  have : (dm c : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [nx]; field_simp
theorem dm_twc_eq (c : Cl x) (t : ℝ) : dm (unramifiedTwistClass c t) = dm c := by rw [← tw_re]; exact rank_class_twist (nu_cont _) _
theorem sum_dim_segment (p : Cl x × ℕ) : ((str p).map dm).sum = dm p.1 * (p.2 + 1) := by
  rw [str_t, Multiset.map_map]
  simp [Function.comp_def, dm_twc_eq, mul_comm]
  ring
theorem sum_ex {p : Cl x × ℕ} (h : 0 < dm p.1) : ((str p).map ex).sum = wt p * nx p.1 := by
  rw [str_t, Multiset.map_map]
  have e : ∀ t : ℝ, ex (unramifiedTwistClass p.1 t) = dm p.1 * (nx p.1 + t) := fun t => by
    rw [ex_mul (by rwa [dm_twc_eq]), dm_twc_eq, nx_twc_eq_add h]
  show ∑ i ∈ Finset.range (p.2 + 1), ex (unramifiedTwistClass p.1 ((i : ℝ) - p.2 / 2)) = _
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_range_sub_half_eq_zero]
  simp [wt]; ring
theorem seg_sums {a : Cl x} {M : Multiset (Cl x × ℕ)} (s : IsUnlinkedSegmentProduct a M) (h : 0 < dm a) :
    (M.map wt).sum = dm a ∧ (M.map fun p => wt p * nx p.1).sum = ex a := by
  obtain ⟨e1, e2⟩ := ex_supp h
  rw [s.supp, Multiset.map_bind, Multiset.sum_bind] at e1 e2
  constructor
  · rw [e2, Multiset.map_congr rfl fun p _ => sum_dim_segment p, Nat.cast_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun p _ => by simp [wt])
  · rw [e1]
    exact congrArg _ (Multiset.map_congr rfl fun p m => (sum_ex (s.cu p m).pos).symm)
theorem q_of {t : ℝ} (h : ∃ j : ℤ, t = 1 / 4 + j / 2) (a : |t| < 1 / 2) : t = 1 / 4 ∨ t = -1 / 4 := by
  obtain ⟨j, rfl⟩ := h
  rw [abs_lt] at a
  have h1 : (j : ℝ) < 1 := by linarith [a.2]
  have h2 : (-2 : ℝ) < j := by linarith [a.1]
  have h1' : j < 1 := by exact_mod_cast h1
  have h2' : -2 < j := by exact_mod_cast h2
  have : j = 0 ∨ j = -1 := by omega
  rcases this with rfl | rfl <;> norm_num
theorem z_of {t : ℝ} (h : ∃ j : ℤ, t = 0 + j / 2) (a : |t| < 1 / 2) : t = 0 := by
  obtain ⟨j, rfl⟩ := h
  rw [abs_lt] at a
  have h1 : (j : ℝ) < 1 := by linarith [a.2]
  have h2 : (-1 : ℝ) < j := by linarith [a.1]
  have h1' : j < 1 := by exact_mod_cast h1
  have h2' : -1 < j := by exact_mod_cast h2
  have : j = 0 := by omega
  simp [this]
theorem s_plus {M : Multiset (Cl x × ℕ)} {r : ℝ} (s1 : (M.map wt).sum = r)
    (s2 : (M.map fun p => wt p * nx p.1).sum = 0) : (M.map fun p => wt p * (nx p.1 + 1 / 4)).sum = r / 4 := by
  simp only [mul_add]
  rw [Multiset.sum_map_add, s2, Multiset.sum_map_mul_right, s1]; ring
theorem s_plus' {M : Multiset (Cl x × ℕ)} (h : ∀ p ∈ M, nx p.1 = 1 / 4 ∨ nx p.1 = -1 / 4) {r : ℝ} (s1 : (M.map wt).sum = r)
    (s2 : (M.map fun p => wt p * nx p.1).sum = 0) : (M.map fun p => wt p * max (nx p.1 + 1 / 4) 0).sum = r / 4 := by
  rw [← s_plus s1 s2]
  refine congrArg _ (Multiset.map_congr rfl fun p m => ?_)
  rw [max_eq_left]
  rcases h p m with a | a <;> rw [a] <;> norm_num
theorem s_minus {M : Multiset (Cl x × ℕ)} (h : ∀ p ∈ M, nx p.1 = 1 / 4 ∨ nx p.1 = -1 / 4) :
    (M.map fun p => wt p * max (nx p.1 + -(1 / 4)) 0).sum = 0 := by
  refine Multiset.sum_eq_zero fun y m => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 m
  rw [max_eq_right, mul_zero]
  rcases h p hp with a | a <;> rw [a] <;> norm_num
theorem s_zero {M : Multiset (Cl x × ℕ)} (h : ∀ p ∈ M, nx p.1 = 0) {y : ℝ} (hy : y = 0) :
    (M.map fun p => wt p * max (nx p.1 + y) 0).sum = 0 := by
  refine Multiset.sum_eq_zero fun z m => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 m
  rw [h p hp, hy]; simp
end loc
section
variable {k : Fld} [NumberField k]
theorem seg_u (I : In) {σ : CF k} (u : σ.f.Unitary) (v : AutomorphicTensorProduct.Pl k) :
    ((sg (localComponentClass σ.f v)).map wt).sum = σ.rk ∧ ((sg (localComponentClass σ.f v)).map fun p => wt p * nx p.1).sum = 0 := by
  have s := isUnlinkedSegmentProduct_localComponentClass I σ v
  obtain ⟨-, -, -, d, -⟩ := I.glob k _ σ.f v σ.2
  have pos : 0 < dm (localComponentClass σ.f v) := d.symm ▸ σ.2
  have e := seg_sums s pos
  refine ⟨by rw [e.1, d], ?_⟩
  rw [e.2, ex_mul pos, Ex.nx pos (cc_unit u v), mul_zero]
theorem cen (I : In) (dx : ExponentDictionary) {σ : CF k} (u : σ.f.Unitary) (v : AutomorphicTensorProduct.Pl k) (c : ℝ) (h : ∀ e ∈ exF v σ, ∃ m : ℤ, e = c + m / 2)
    {p : Cl (ptV k v) × ℕ} (m : p ∈ sg (localComponentClass σ.f v)) : ∃ j : ℤ, nx p.1 = c + j / 2 := by
  have s := isUnlinkedSegmentProduct_localComponentClass I σ v
  have cp := s.cu p m
  have mem : unramifiedTwistClass p.1 (((0 : ℕ) : ℝ) - p.2 / 2) ∈ supp (localComponentClass σ.f v) := by
    rw [s.supp]
    refine Multiset.mem_bind.2 ⟨p, m, ?_⟩
    rw [str_t]
    exact Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩
  obtain ⟨j, hj⟩ := h _ (((dx k σ v u).1 _).2 ⟨_, mem, rfl⟩)
  rw [nx_twc_eq_add cp.pos] at hj
  refine ⟨j + p.2, ?_⟩
  push_cast at hj ⊢
  linarith
theorem hg_shift (I : In) (σ : CF k) (v : AutomorphicTensorProduct.Pl k) :
    hg 0 (sg (localComponentClass σ.f v)) = ((sg (localComponentClass (U σ).f v)).map fun p => wt p * max (nx p.1 + yy σ) 0).sum := by
  have s := isUnlinkedSegmentProduct_localComponentClass I (U σ) v
  obtain ⟨-, -, -, d, -, -, ht, -⟩ := I.glob k _ (U σ).f v σ.2
  have pos : 0 < dm (localComponentClass (U σ).f v) := d.symm ▸ σ.2
  have e : localComponentClass σ.f v = tw (nu _ (yy σ : ℂ)) (localComponentClass (U σ).f v) := by
    conv_lhs => rw [f_eq σ]
    exact ht _
  rw [e, sg_eq_of_isUnlinkedSegmentProduct₂ (s.tw pos (nu_cont _)), hg_eq, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p m => ?_)
  have cp := s.cu p m
  simp only [Function.comp, wt, tw_re, nx_twc_eq_add cp.pos, sub_zero]
  rw [dm_twc_eq]
end
end CyclicBaseChange.ShiftZeroMember
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ShiftZeroMember
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary)
variable {k : Fld} [NumberField k]
def H (v : AutomorphicTensorProduct.Pl k) (σ : CF k) : ℝ := hg 0 (sg (localComponentClass σ.f v))
theorem pair (I : In) (hs : Sym) (dx : ExponentDictionary) {v : AutomorphicTensorProduct.Pl k} (iv : Inv (exF (k := k) v)) {σ : CF k} (hy : |yy σ| < 1 / 2)
    (h1 : ∀ e ∈ exF v σ, ∃ m : ℤ, e = 0 + m / 2) (h2 : ∀ e ∈ exF v (th σ), ∃ m : ℤ, e = 0 + m / 2) :
    H v σ + H v (th σ) ≤ (σ.rk : ℝ) / 4 ∧ (yy σ = 0 → H v σ + H v (th σ) = 0) := by
  have uU : (U σ).f.Unitary := unitaryNormalisation_unitary σ
  obtain ⟨eU, eY⟩ := (hs k).1 σ
  have e1 : H v σ = ((sg (localComponentClass (U σ).f v)).map fun p => wt p * max (nx p.1 + yy σ) 0).sum := hg_shift I σ v
  have e2 : H v (th σ) = ((sg (localComponentClass (U σ).f v)).map fun p => wt p * max (nx p.1 + -yy σ) 0).sum := by
    rw [H, hg_shift I (th σ) v, eU, eY]
  have s1 : ((sg (localComponentClass (U σ).f v)).map wt).sum = (σ.rk : ℝ) := (seg_u I uU v).1
  have s2 := (seg_u I uU v).2
  have sm : ∀ p ∈ sg (localComponentClass (U σ).f v), |nx p.1| < 1 / 2 := fun p m => (small_iff_abs_exponent_lt_half.1 (small_segments_localComponentClass I v uU) p m).2
  have A : ∀ e ∈ exF v (U σ), ∃ m : ℤ, e + yy σ = m / 2 := fun e me => by
    have : e + yy σ ∈ exF v σ := by rw [iv.sh σ]; exact Multiset.mem_map_of_mem (· + yy σ) me
    obtain ⟨m, hm⟩ := h1 _ this
    exact ⟨m, by linarith⟩
  have B : ∀ e ∈ exF v (U σ), ∃ m : ℤ, e - yy σ = m / 2 := fun e me => by
    have : e + yy (th σ) ∈ exF v (th σ) := by
      rw [iv.sh (th σ), eU]; exact Multiset.mem_map_of_mem (· + yy (th σ)) me
    obtain ⟨m, hm⟩ := h2 _ this
    exact ⟨m, by rw [eY] at hm; linarith⟩
  obtain ⟨e0, m0⟩ := Multiset.exists_mem_of_ne_zero (iv.ne (U σ))
  obtain ⟨a, ha⟩ := A e0 m0
  obtain ⟨b, hb⟩ := B e0 m0
  have y4 : yy σ = ((a - b : ℤ) : ℝ) / 4 := by push_cast; linarith
  have r0 : (0 : ℝ) ≤ (σ.rk : ℝ) := Nat.cast_nonneg _
  rw [abs_lt, y4] at hy
  have c1 : ((a - b : ℤ) : ℝ) < 2 := by linarith [hy.2]
  have c2 : (-2 : ℝ) < ((a - b : ℤ) : ℝ) := by linarith [hy.1]
  have c1' : a - b < 2 := by exact_mod_cast c1
  have c2' : -2 < a - b := by exact_mod_cast c2
  have c : a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by omega
  rcases c with c | c | c
  · have y0 : yy σ = 0 := by rw [y4, c]; simp
    have Z : ∀ p ∈ sg (localComponentClass (U σ).f v), nx p.1 = 0 := fun p m => z_of (cen I dx uU v 0 (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j, by rw [y0] at hj; linarith⟩) m) (sm p m)
    have f1 : H v σ = 0 := by rw [e1]; exact s_zero Z y0
    have f2 : H v (th σ) = 0 := by rw [e2]; exact s_zero Z (by rw [y0, neg_zero])
    exact ⟨by rw [f1, f2]; linarith, fun _ => by rw [f1, f2, add_zero]⟩
  · have y0 : yy σ = 1 / 4 := by rw [y4, c]; norm_num
    have Q : ∀ p ∈ sg (localComponentClass (U σ).f v), nx p.1 = 1 / 4 ∨ nx p.1 = -1 / 4 := fun p m => q_of (cen I dx uU v (1 / 4) (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j - 1, by rw [y0] at hj; push_cast; linarith⟩) m) (sm p m)
    have f1 : H v σ = (σ.rk : ℝ) / 4 := by rw [e1, y0]; exact s_plus' Q s1 s2
    have f2 : H v (th σ) = 0 := by rw [e2, y0]; exact s_minus Q
    exact ⟨by rw [f1, f2, add_zero], fun e => by rw [y0] at e; norm_num at e⟩
  · have y0 : yy σ = -(1 / 4) := by rw [y4, c]; norm_num
    have Q : ∀ p ∈ sg (localComponentClass (U σ).f v), nx p.1 = 1 / 4 ∨ nx p.1 = -1 / 4 := fun p m => q_of (cen I dx uU v (1 / 4) (fun e me => by
      obtain ⟨j, hj⟩ := A e me
      exact ⟨j, by rw [y0] at hj; push_cast; linarith⟩) m) (sm p m)
    have f1 : H v σ = 0 := by rw [e1, y0]; exact s_minus Q
    have f2 : H v (th σ) = (σ.rk : ℝ) / 4 := by rw [e2, y0, neg_neg]; exact s_plus' Q s1 s2
    exact ⟨by rw [f1, f2, zero_add], fun e => by rw [y0] at e; norm_num at e⟩
theorem posPart_segments_eq_sum (B : Isob k) (v : AutomorphicTensorProduct.Pl k) : hg 0 (isobaricSegments B v) = (B.map (H v)).sum := by
  rw [isobaricSegments, isobaricLocalClasses, Multiset.bind_map, hg_bind]; rfl
theorem sum_th {B : Isob k} (sy : B.map th = B) (v : AutomorphicTensorProduct.Pl k) : (B.map (H v)).sum = (B.map fun σ => H v (th σ)).sum := by
  conv_lhs => rw [← sy, Multiset.map_map]
  rfl
theorem sum_rk (B : Isob k) : (B.map fun σ => (σ.rk : ℝ) / 4).sum = (rank B : ℝ) / 4 := by
  rw [show (fun σ : CF k => (σ.rk : ℝ) / 4) = fun σ => (σ.rk : ℝ) * (1 / 4) from funext fun _ => by ring,
    Multiset.sum_map_mul_right, rank, Nat.cast_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def]
  ring
end CyclicBaseChange.ShiftZeroMember
end
end
