import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.O (eq_Z isIntegral_apply_of_mem_chart)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {x : F} {W W' V V' : ValuationSubring F}
theorem specializes_mono_field (l : L ≤ L') (h : PlaceLiesInResidueDisc L' x W V) : PlaceLiesInResidueDisc L x W V := ⟨h.1, fun a ⟨y, m, e, b, i, j, k⟩ => h.2 a ⟨y, m, e, b, ⟨l i.1, i.2⟩, j, l k.1, k.2⟩⟩
theorem valuation_map_lt_one_iff_of_mem_iff {σ : F ≃+* F} (h : ∀ a ∈ L, σ a ∈ W' ↔ a ∈ W) {a : F} (m : a ∈ L) : W'.valuation (σ a) < 1 ↔ W.valuation a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀, h _ (inv_mem m), map_eq_zero]
theorem p0_mv {σ : F ≃+* F} {g} (Z : eq_Z v L σ g) (sx : σ x = x) (xL : x ∈ L) (h : ∀ a ∈ L, σ a ∈ W' ↔ a ∈ W) (k : ∀ a ∈ L, σ a ∈ V' ↔ a ∈ V) (pl : IsPlaceTrivialOnConstants (Qb p) V') (z : PlaceLiesInResidueDisc L x W V) : PlaceLiesInResidueDisc L x W' V' := by
  refine ⟨pl, σ.surjective.forall.2 fun a m => ?_⟩
  have aL := (Z.mem a).1 (a0_L m)
  obtain ⟨y, m, e, b, i, j, l⟩ := m
  obtain ⟨b, rfl⟩ := σ.surjective b
  have ⟨sy, yL⟩ : σ y = y ∧ y ∈ L := by
    rcases e with rfl | rfl
    exacts [⟨sx, xL⟩, ⟨by rw [map_inv₀, sx], inv_mem xL⟩]
  have ch : ∀ b, σ b ∈ ModelChart L y → b ∈ ModelChart L y := fun b m => ⟨(Z.mem b).1 m.1, by
    simpa using isIntegral_apply_of_mem_chart σ.symm (S := Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))) (Subring.subset_closure (.inl (σ.symm_apply_eq.2 sy.symm)))
      (fun c l => Subring.subset_closure (.inr ⟨_, (Z.symm.nrm c).trans_le l, (Z.symm.cst c).symm⟩)) m⟩
  have bL := (ch b i).1
  obtain ⟨c, c1, c2⟩ := z.2 a ⟨y, (h y yL).1 (sy.symm ▸ m), e, b, ch b i, ((W.valuation_le_one_iff _).2 ((h b bL).1 ((W'.valuation_le_one_iff _).1 j.le))).eq_of_not_lt
    fun o => ((valuation_map_lt_one_iff_of_mem_iff h bL).2 o).ne j, ch _ (map_mul σ a b ▸ l)⟩
  exact ⟨g c, by rw [← Z.cst, ← map_sub]; exact (valuation_map_lt_one_iff_of_mem_iff k (sub_mem aL (L.algebraMap_mem c))).2 c1, fun o => (Z.nrm c).trans_lt (c2 ((valuation_map_lt_one_iff_of_mem_iff h aL).1 o))⟩
theorem p0_cg (v : AbsoluteValue F ℝ) (xL : x ∈ L) (h : ∀ a ∈ L, a ∈ W' ↔ a ∈ W) (z : PlaceLiesInResidueDisc L x W V) : PlaceLiesInResidueDisc L x W' V :=
  p0_mv (v := v) (σ := .refl F) (g := .refl _) ⟨fun _ => .rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ rfl xL h (fun _ _ => .rfl) z.1 z
theorem place_lies_in_unique_disc (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (gd : Gd v D L x) (P : IsSpecialFibrePoint₂ p v W) (P' : IsSpecialFibrePoint₂ p v W') (z : PlaceLiesInResidueDisc L x W V) (z' : PlaceLiesInResidueDisc L x W' V) : ∀ a ∈ L, a ∈ W → a ∈ W' := fun a m i => by
  have K : ∀ f ≠ 0, f ∈ ModelLocalRing L x W' → f⁻¹ ∈ ModelLocalRing L x W → ¬ W'.valuation f < 1 := fun f f0 m n o => by
    obtain ⟨c, c1, c2⟩ := z'.2 f m
    have l : v (c • f⁻¹) < 1 := by rw [abv_smul_eq_norm_mul vc]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (c2 o) (P.1 _ (a0_W P n))
    obtain ⟨e, e1, e2⟩ := z.2 _ (a0_sat P gd n l.le)
    obtain ⟨d, d1, -⟩ := z.2 _ n
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique z.1 (c := 1) (by
      rw [show c • f⁻¹ - algebraMap (Qb p) F 1 = -((f - algebraMap _ F c) * f⁻¹) by rw [Algebra.smul_def, map_one]; field_simp; ring, Valuation.map_neg, map_mul]
      exact mul_lt_one_of_lt_of_le c1 ((V.valuation_le_one_iff _).2 (mem_of_valuation_sub_algebraMap_lt_one z.1 d1))) e1
    simpa using e2 (a0_lt P l)
  obtain ⟨b, ⟨y, n, e, f, j, k, l⟩, o⟩ := gd.2.2 W P a m i
  have xL := gd.1.1.1
  have ch : ∀ y ∈ L, y ∈ ModelChart L y := fun y m => ⟨m, isIntegral_algebraMap (x := (⟨y, Subring.subset_closure (Set.mem_insert _ _)⟩ : Subring.closure _))⟩
  have yL : y ∈ L := e.elim (· ▸ xL) (· ▸ inv_mem xL)
  have yW : y ∈ W' := by_contra fun u => K y⁻¹ (inv_ne_zero fun o => u (o ▸ zero_mem _)) (a0_lr ((W'.mem_or_inv_mem y).resolve_left u) (e.symm.imp (fun o => by rw [o, inv_inv]) (congrArg _)) (ch _ (inv_mem yL)))
    (by rw [inv_inv]; exact a0_lr n e (ch y yL)) (by rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, inv_inv]; exact .inr u)
  have := K f (fun o => by simp [o] at k) (a0_lr yW e j) (a0_inv (a0_lr n e j) k)
  simpa using add_mem (P'.2.1 _ o) (a0_W P' ⟨y, yW, e, f, j, ((W'.valuation_le_one_iff _).2 (mem_of_mem_modelChart P' yW j)).eq_of_not_lt this, l⟩)
end
end ProPGrothendieck.CurveTowers.A.P
