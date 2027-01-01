import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.RestrictionEquivariance
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.CocycleProjector
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction


namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def iwasawaAlgebraRelationData (M : Dat p) (r0 : Fin M.R) : vectorRelationData (padicIntMvPowerSeries p M.h) M.R M.f where
  d := fun r => th p (M.δ r) - 1
  ρ := Matrix.of M.ρ
  u := Matrix.of fun i k => (M.ρ_uni r0 k).choose i
  r0 := r0
  hd := funext fun k => M.d_ρ k
  hu := by
    ext1 l k
    have := (M.ρ_uni r0 k).choose_spec l
    rw [mul_apply, Finset.sum_congr rfl fun i _ => mul_comm _ _]
    refine this.trans ?_
    by_cases h : l = k <;> simp [h, Matrix.one_apply]

theorem specialize_character {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}
    (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (a : Fin m → ℕ∞) (x : Fin h → ℤ_[p]) :
    sp a (br β x) = br (zb a β) x := by
  rw [specialize_eq_twist, br, twist_expSeries, specializationFactors_mul_eq_zb, br]

theorem specialize_X_zero₂ {CC : Type} [NontriviallyNormedField CC] (a : Fin m → ℕ∞) :
    sp a (MvPowerSeries.X 0 : PS m CC) = MvPowerSeries.X 0 := by
  rw [specialize_eq_twist, seriesTwist_X]; simp [specializationFactors]

theorem specialize_zero {CC : Type} [NontriviallyNormedField CC] (f : PS m CC) : sp 0 f = f := by
  ext I
  change sp 0 f I = _
  unfold sp
  rw [if_pos fun i hi => absurd hi (by simp)]

variable (Z : LeafData₂ p m)

theorem m0_hT : Z.M.Tan Z.G.io Z.β Z.B.wt := by rw [LatticeWithFormBasis.wt, Z.hw]; exact Z.tan
theorem m0_lin : ∀ i a, Z.β i a = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (a l)) * Z.β i (Pi.single l 1) :=
  fun i => ((m0_hT Z).2.2 i).2.1
theorem m0_add : ∀ i a b, Z.β i (a + b) = Z.β i a + Z.β i b := beta_add_of_lin _ (m0_lin Z)

def m0_Φ : padicIntMvPowerSeries p Z.M.h →+* PS m Z.G.CC := (leafRestrictionRingHom Z.G.io Z.β).comp (zA p)
theorem m0_Φ_apply (g : padicIntMvPowerSeries p Z.M.h) : m0_Φ Z g = onL Z.G.io Z.β (zA p g) := leafRestrictionRingHom_apply _ _ _
def m0_S : Subring (PS m Z.G.CC) := genericCharacterSumSubring Z.β Set.univ (m0_add Z) (Set.mem_univ _) fun _ _ _ _ => Set.mem_univ _
theorem m0_Φ_mem (g : padicIntMvPowerSeries p Z.M.h) : m0_Φ Z g ∈ m0_S Z := by
  rw [m0_Φ_apply]; exact leafRestriction_mem_genericCharacterSums Z.G.io_norm (m0_lin Z) (zA_mem_H g)
def m0_X : vectorRelationData (PS m Z.G.CC) Z.M.R Z.M.f := (iwasawaAlgebraRelationData Z.M Z.r0).map (m0_Φ Z)
def m0_G : PS m Z.G.CC := ∑ k ∈ Finset.range (p ^ Z.j), br Z.β (Z.M.δ Z.r0) ^ k
def m0_c : PS m Z.G.CC := MvPowerSeries.X 0 * m0_G Z
def m0_τ (σ : Z.Y.Γ) : PS m Z.G.CC →+* PS m Z.G.CC :=
  seriesTwistRingHom (MulSemiringAction.toRingHom Z.Y.Γ Z.G.CC σ) fun i => Z.Y.ch σ (Z.B.wt i)
theorem m0_τ_apply (σ : Z.Y.Γ) (f : PS m Z.G.CC) : m0_τ Z σ f = Z.Y.act Z.B.wt σ f := rfl
theorem leafRestriction_galoisAction (σ : Z.Y.Γ) (f : padicComplexPowerSeries p Z.M.h) :
    onL Z.G.io Z.β (semilinearSeriesAction₂ p Z.M.act (Z.Y.res σ) f) = m0_τ Z σ (onL Z.G.io Z.β f) :=
  leafRestriction_inertiaAction (m0_lin Z) _ _ _ _ (Z.Y.galoisEmbeddingEquivariant σ) (Z.eqv σ) f
theorem m0_τ_mem (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ m0_S Z) : m0_τ Z σ f ∈ m0_S Z :=
  twist_mem_genericCharacterSums (m0_add Z) (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _) _ (Z.Y.isom σ) _
    (fun i => by rw [Gal.ch, norm_zpow, Z.G.io_norm, W71.Ch.norm_chi_eq_one, _root_.one_zpow])
    (fun a _ => ⟨_, Set.mem_univ _, fun i => (Z.eqv σ i a).symm⟩) hf
theorem m0_τ_ne (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ≠ 0) : m0_τ Z σ f ≠ 0 := fun h0 => by
  have := Z.fieldAction_embedding σ f
  rw [← m0_τ_apply, h0, map_zero, map_eq_zero_iff _ (Z.τK σ).injective] at this
  exact toFraction_ne_zero hf this

theorem m0_res_mem (σ : Z.Y.Γ) : Z.Y.res σ ∈ Z.M.act.G := Z.H0_le (Z.Y.res_mem σ)
theorem m0_d_eq (r : Fin Z.M.R) : (m0_X Z).d r = br Z.β (Z.M.δ r) - 1 :=
  (m0_Φ_apply Z _).trans (leafModule_d_eq_exp_sub_one Z.M (m0_hT Z) r)

theorem m0_q_eq : Z.q = m0_c Z * (m0_X Z).D := by
  have e : ∀ n : ℕ, br Z.β (n • Z.M.δ Z.r0) = br Z.β (Z.M.δ Z.r0) ^ n := fun n => by
    induction n with
    | zero => simpa using character_zero₂ (m0_add Z)
    | succ k ih => rw [succ_nsmul, character_add₂ (m0_add Z), ih, pow_succ]
  have e2 : (m0_X Z).D = br Z.β (Z.M.δ Z.r0) - 1 := m0_d_eq Z _
  rw [e2, m0_c, mul_assoc, m0_G, geom_sum_mul, ← e, LeafData₂.q, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem m0_q_ne (a : Fin m → ℕ∞) : sp a Z.q ≠ 0 := by
  rw [LeafData₂.q, specialize_mul, specialize_X_zero₂, ← specializeRingHom_apply, map_sub, map_one, specializeRingHom_apply, specialize_character]
  refine mul_ne_zero (mvPowerSeries_X_ne_zero₂ 0) fun h0 => ?_
  have h1 : Z.β 0 ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) = 0 := congrFun (eq_zero_of_expSeries_eq_one (sub_eq_zero.mp h0)) 0
  rw [tan_smul Z.M (m0_hT Z), map_pow, map_pow, map_natCast, map_natCast] at h1
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) Z.r0_ne h1

theorem m0_G_mem : m0_G Z ∈ m0_S Z := sum_mem fun _ _ => pow_mem (character_mem_genericCharacterSums (Set.mem_univ _)) _
theorem m0_c_mem : m0_c Z ∈ m0_S Z := mul_mem (X_mem_genericCharacterSums (m0_add Z) (Set.mem_univ _) 0) (m0_G_mem Z)
theorem m0_D_mem : (m0_X Z).D ∈ m0_S Z := m0_Φ_mem Z _
theorem m0_q_mem : Z.q ∈ m0_S Z := m0_q_eq Z ▸ mul_mem (m0_c_mem Z) (m0_D_mem Z)
end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
