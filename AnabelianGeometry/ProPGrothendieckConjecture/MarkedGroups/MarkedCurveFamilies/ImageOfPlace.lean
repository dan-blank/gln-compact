import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelDegree

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
theorem toAdd_map_eq_toZModPow_mul {m : ℕ} (φ : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ m))) (a : ℤ_[p]) :
    (φ (.ofAdd a)).toAdd = PadicInt.toZModPow m a * (φ (.ofAdd 1)).toAdd := by
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m a)
  have e' : a = a.appr m • (1 : ℤ_[p]) + p ^ m • b := by simpa [sub_eq_iff_eq_add'] using e
  have z : ((p ^ m : ℕ) : ZMod (p ^ m)) = 0 := ZMod.natCast_self _
  generalize a.appr m = n at e'
  rw [e', ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow, map_add, map_nsmul, map_nsmul]
  simp only [nsmul_eq_mul, z, zero_mul, add_zero, map_one, mul_one]
theorem mark_exponents_eq (M : MarkedGroupWithDouble p) (k : MulAut M.Q) (v : _ → ℤ_[p]) (t : _ → M.Q) (h : ∀ c, k (M.x c) = t c * M.u c (.ofAdd (v c)) * (t c)⁻¹) (c c') : v c = v c' := by
  classical
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let d : Fin (M.n + 1) → ZMod (p ^ m) := Pi.single c 1 - Pi.single c' 1
  have R : ∀ (a b : Fin M.g → Multiplicative (ZMod (p ^ m))) (y : Fin (M.n + 1) → _), CuspedSurfaceGroupWeights.rel a b y = ∏ j, y j := fun a b y => by
    simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn, -List.ofFn_succ]
  obtain ⟨T, ⟨-, -, -, hT⟩, -⟩ := M.mk'.2.2.2 (Multiplicative (ZMod (p ^ m))) (IsPGroup.of_card (n := m) (Nat.card_zmod _)) 1 1 (fun j => .ofAdd (d j))
    (by rw [R, ← ofAdd_sum]; simp [d])
  have r := congrArg (T.comp k.toMonoidHom) M.mk'.2.2.1
  have r' : CuspedSurfaceGroupWeights.rel (fun i => T (k (M.a i))) (fun i => T (k (M.b i))) (fun j => T (k (M.x j))) = 1 := by
    simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def, -List.ofFn_succ] using r
  have s : ∀ j, (T (k (M.x j))).toAdd = PadicInt.toZModPow m (v j) * d j := fun j => by
    have := toAdd_map_eq_toZModPow_mul (T.comp (M.u j)) (v j)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, (M.lop j).2, hT] at this
    rw [h, T.map_mul, T.map_mul, T.map_inv, mul_inv_cancel_comm, this, toAdd_ofAdd]
  have := congrArg Multiplicative.toAdd r'
  rw [R, toAdd_prod] at this
  simpa [s, d, mul_sub, Pi.single_apply, sub_eq_zero] using this
theorem mark_ne_one (M : MarkedGroupWithDouble p) (c) : M.x c ≠ 1 := (grp_cusp_max p M.Y.odd M.pro M.mk' c).1
theorem exists_actsOnSecondHomologyBy_of_preserves_marks (M : MarkedGroupWithDouble p) (k : MulAut M.Q) (hk : Continuous k) (h : ∀ c, ∃ d, ∀ z, z ∈ Cyc (M.x c) ↔ d⁻¹ * k z * d ∈ Cyc (M.x c)) : ∃ v t, M.RaisesMarksToPower k v t := by
  have U : ∀ c z, z ∈ Cyc (M.x c) → ∃ a, M.u c (.ofAdd a) = z := fun c z m => by
    obtain ⟨e, e1, e2, e3⟩ := exists_padicInt_hom_range_cyc p M.pro (M.x c)
    obtain ⟨a, rfl⟩ := (e3 z).1 m
    exact ⟨a.toAdd, padicInt_hom_ext_one p _ _ (M.lop c).1 e1 ((M.lop c).2.trans e2.symm) a⟩
  choose t ht using h
  choose v hv using fun c => U c _ ((ht c _).1 (grp_self _))
  have e : ∀ c, k (M.x c) = t c * M.u c (.ofAdd (v c)) * (t c)⁻¹ := fun c => by rw [hv]; group
  have P : ∀ (f : M.Q →* M.Q) w, Continuous f → f (M.x 0) = M.u 0 (.ofAdd w) → ∀ a, f (M.u 0 (.ofAdd a)) = M.u 0 (.ofAdd (w * a)) := fun f w c e a =>
    padicInt_hom_ext_one p (f.comp (M.u 0)) ((M.u 0).comp (padicMulHom p w)) (c.comp (M.lop 0).1) ((M.lop 0).1.comp (padicMulHom_cont p w))
      (by show f (M.u 0 _) = M.u 0 (.ofAdd (w * 1)); rw [(M.lop 0).2, mul_one, e]) (.ofAdd a)
  obtain ⟨a, ha⟩ := U 0 _ ((ht 0 (k.symm (t 0 * M.x 0 * (t 0)⁻¹))).2 (by simpa [mul_assoc] using grp_self _))
  have q := P ((MulAut.conj (t 0)⁻¹).toMonoidHom.comp k.toMonoidHom) (v 0) ((continuous_const.mul hk).mul continuous_const) (by simp [hv]) a
  have q' : M.u 0 (.ofAdd (1 - v 0 * a)) = 1 := by
    rw [ofAdd_sub, map_div, ← q, ha, (M.lop 0).2]
    simp [mul_assoc]
  have un : IsUnit (v 0) := isUnit_of_mul_isUnit_left (y := a) ((IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right fun ⟨w, hw⟩ => mark_ne_one M 0 (by
    simpa [(M.lop 0).2] using (P 1 w continuous_const (by rw [hw, q']; rfl) w⁻¹.1).symm))
  exact ⟨un.unit, t, hk, fun c => by rw [e, mark_exponents_eq M k v t e c 0]; rfl⟩
end ProPGrothendieck.MarkedSurfaceGroups
