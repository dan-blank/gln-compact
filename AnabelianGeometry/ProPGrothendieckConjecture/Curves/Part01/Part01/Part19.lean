import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularMatrices
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.NormalFormOnCusps
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.PermutationOfCusps
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsOrderKernel

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
theorem transfer_eq_prod_of_section {G A : Type} [Group G] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] [Fintype (G ⧸ H)] (φ : H →* A) (r : G ⧸ H → G) (hr : ∀ q, (r q : G ⧸ H) = q) (g : G) (m : ∀ q, (r q)⁻¹ * (g * r (g⁻¹ • q)) ∈ H) :
    φ.transfer g = ∏ q, φ ⟨_, m q⟩ := by
  rw [φ.transfer_def ⟨_, Subgroup.isComplement_range_left hr⟩, Subgroup.leftTransversals.diff]
  refine Finset.prod_congr (by congr!) fun q _ => congrArg φ (Subtype.ext ?_)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, Subgroup.IsComplement.leftQuotientEquiv_apply hr, smul_eq_mul]
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P]
theorem sum_cusp_degrees_eq_index {k : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p g n P} {V : Subgroup P} {i : Fin k → Fin n} {q e} (cs : OrbifoldSurfaceGroup.IsOpenSubgroupCusps S V i q e) (c : Fin n) : ∑ b : {b // i b = c}, p ^ e b = V.index := by
  have h1 : ∀ b, i b = c → ∀ s t : ℤ_[p], q b * S.c c (ofAdd s) * (q b * S.c c (ofAdd t))⁻¹ ∈ V ↔ PadicInt.toZModPow (e b) s = PadicInt.toZModPow (e b) t := by
    rintro b rfl s t
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, ← cs.1, ofAdd_sub, map_div, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc]
  have := Nat.card_eq_of_bijective (fun z : Σ b : {b // i b = c}, ZMod (p ^ e b) => (((q z.1 * S.c c (ofAdd (z.2.val : ℤ_[p])))⁻¹ : P) : P ⧸ V)) ⟨by
    rintro ⟨⟨b, x⟩, m⟩ ⟨⟨b', x'⟩, m'⟩ h
    have h := QuotientGroup.eq.1 h
    rw [inv_inv] at h
    obtain rfl : b = b' := (cs.2 c (q b * S.c c (ofAdd (m.val : ℤ_[p])))).unique ⟨x, 1, one_mem _, _, by rw [one_mul]⟩ ⟨x', _, h, ofAdd (m'.val : ℤ_[p]), by group⟩
    have := (h1 b x _ _).1 h
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    exact congrArg (Sigma.mk _) this, QuotientGroup.mk_surjective.forall.2 fun y => by
    obtain ⟨b, ⟨x, v, m, t, h⟩, -⟩ := cs.2 c y⁻¹
    refine ⟨⟨⟨b, x⟩, PadicInt.toZModPow _ t.toAdd⟩, QuotientGroup.eq.2 ?_⟩
    convert mul_mem ((h1 b x (PadicInt.toZModPow (e b) t.toAdd).val t.toAdd).2 (by rw [map_natCast, ZMod.natCast_zmod_val])) (inv_mem m) using 1
    rw [← inv_inv y, h, ofAdd_toAdd]; group⟩
  simpa [Nat.card_sigma, Subgroup.index] using this
theorem isFreeProPOn_of_surfaceGroup_with_cusp {m N : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p g (m + 1) P) (σ : Fin (N + 2) ≃ Fin m ⊕ Fin g ⊕ Fin g) : IsFreeProPOn₂ p (Sum.elim (fun i => T.c i.castSucc (ofAdd 1)) (Sum.elim T.a T.b) ∘ σ) := by
  refine ⟨T.pro, fun G _ _ h α => ?_⟩
  have k : ∀ {G : Type} [Group G] (u v : Fin g → G) (w : Fin (m + 1) → G), CuspidalExtension.rel u v w = CuspidalExtension.rel u v (fun i => w (Fin.castSucc i)) * w (Fin.last m) := fun u v w => by
    simp only [CuspidalExtension.rel, List.ofFn_succ_last, List.prod_append, List.prod_singleton, mul_assoc]
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, u⟩ := T.univ G h (fun i => α (σ.symm (.inr (.inl i)))) (fun i => α (σ.symm (.inr (.inr i))))
    (Fin.snoc (α := fun _ => G) (fun i => α (σ.symm (.inl i))) (CuspidalExtension.rel (fun i => α (σ.symm (.inr (.inl i)))) (fun i => α (σ.symm (.inr (.inr i)))) fun i => α (σ.symm (.inl i)))⁻¹) (by rw [k]; simp)
  refine ⟨t, ⟨t1, funext (σ.symm.surjective.forall.2 ?_)⟩, ?_⟩
  · rintro (i | i | i) <;> simp [t2, t3, t4]
  rintro s ⟨s1, rfl⟩
  refine u s ⟨s1, by simp, by simp, Fin.lastCases ?_ (by simp)⟩
  have := T.one
  rw [k] at this
  rw [eq_inv_of_mul_eq_one_right this]
  simp [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def]
variable [Pf P]
variable [Group D] [TopologicalSpace D] [Pf D]
end ProPGrothendieck.CurveTowers.A.P
