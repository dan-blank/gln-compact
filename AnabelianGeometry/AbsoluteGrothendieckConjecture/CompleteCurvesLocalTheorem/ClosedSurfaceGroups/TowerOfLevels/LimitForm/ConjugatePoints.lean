import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.ClassesAtPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Steps.DetectingSubgroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.ScalingLemmas

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {X X1 : Ctx p} {M : L0.Mod X} {M1 : L0.Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)

def transportFormMatrix : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) z1.G.CC := t.N.map z1.G.io
def transportLatticeMatrix₂ : Matrix (Fin M1.h) (Fin M.h) z1.G.CC := Matrix.of fun i i0 => z1.G.zp (t.y.q (Pi.single i0 1) i)

theorem io_chi_ne_zero₂ : z1.G.io (chi p t.y.σ) ≠ 0 := (map_ne_zero _).2 (chi_absGalois_ne_zero _)

theorem exists_left_inverse_transportFormMatrix : ∃ N' : Matrix (Fin (M.d + 1)) (Fin (M1.d + 1)) z1.G.CC, N' * transportFormMatrix t = 1 := by
  obtain ⟨N', -, -, h⟩ := t.lat.2.1
  exact ⟨N'.map z1.G.io, by rw [transportFormMatrix, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]⟩

theorem exists_left_inverse_transportLatticeMatrix : ∃ Q' : Matrix (Fin M.h) (Fin M1.h) z1.G.CC, Q' * transportLatticeMatrix₂ t = 1 := by
  refine ⟨(LinearMap.toMatrix' t.y.q.symm.toLinearMap).map z1.G.zp, ?_⟩
  have : transportLatticeMatrix₂ t = (LinearMap.toMatrix' t.y.q.toLinearMap).map z1.G.zp := by
    ext i j
    simp [transportLatticeMatrix₂, LinearMap.toMatrix'_apply]
  rw [this, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
  simp

theorem beta_transport_eq_chi_mul (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [Pt.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transport_map_add_beta₄ (x : z.G.CC) (a : M.B) : t.map (x + z.β a) = t.map x + z1.β (t.y.q a) := by
  simp only [Tr.map, beta_transport_eq_chi_mul, map_add]
  ring

theorem transport_map_injective₂ : Function.Injective t.map := fun x y h =>
  add_right_cancel (t.γ.injective (mul_left_cancel₀ (io_chi_ne_zero₂ t) h))

theorem transport_map_surjective₂ : Function.Surjective t.map := fun y =>
  ⟨t.γ.symm ((z1.G.io (chi p t.y.σ))⁻¹ * y) - ∑ j, z.G.θ j * z.G.io (t.a j), by
    rw [Tr.map, sub_add_cancel, RingEquiv.apply_symm_apply, mul_inv_cancel_left₀ (io_chi_ne_zero₂ t)]⟩

theorem eqv_transport_map_iff₂ (x x' : z.G.CC) : Eqv z1.β (t.map x) (t.map x') ↔ Eqv z.β x x' :=
  ⟨fun ⟨b, h⟩ => ⟨t.y.q.symm b, transport_map_injective₂ t (by rw [transport_map_add_beta₄, LinearEquiv.apply_symm_apply, h])⟩,
    fun ⟨a, h⟩ => ⟨t.y.q a, by rw [h, transport_map_add_beta₄]⟩⟩

theorem form_transportLatticeMatrix_mulVec (η : Fin M.h → z.G.CC) (j : Fin (M1.d + 1)) :
    z1.G.frm (z1.c j) (transportLatticeMatrix₂ t *ᵥ fun i => t.γ (η i)) =
      z1.G.io (chi p t.y.σ) * (transportFormMatrix t *ᵥ fun j' => t.γ (z.G.frm (z.c j') η)) j := by
  have h : ∀ i0, ∑ i, z1.G.io (z1.c j i) * z1.G.zp (t.y.q (Pi.single i0 1) i) =
      z1.G.io (chi p t.y.σ) * ∑ j', z1.G.io (t.N j j') * t.γ (z.G.io (z.c j' i0)) := fun i0 => by
    have := congrArg z1.G.io (t.lat.2.2 j (Pi.single i0 1))
    simp only [form_single_one₇, map_mul, map_sum, ← t.mapEmbeddingEqSmul] at this
    rw [← this, form, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]; rfl
  simp only [GF.frm, Matrix.mulVec, dotProduct, transportLatticeMatrix₂, transportFormMatrix, Matrix.of_apply, Matrix.map_apply, Finset.mul_sum,
    map_sum, map_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  have := congrArg (· * t.γ (η i0)) (h i0)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc] at this
  exact this

variable (hT : TransportPreservesMultiplicity p)
include hT

theorem towerClassLimits_transport_map_iff (x : z.G.CC) : z1.Cl (t.map x) ↔ z.Cl x := by
  unfold Pt.Cl
  rw [(hT X X1 M M1 z z1 t x).1]

theorem chi_smul_eta_transport_map₂ {x : z.G.CC} (hx : z.Cl x) : z1.G.io (chi p t.y.σ) • Matrix.of (z1.eta (t.map x)) =
    transportLatticeMatrix₂ t * (Matrix.of (z.eta x)).map t.γ * (transportFormMatrix t)ᵀ := by
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, (hT X X1 M M1 z z1 t x).2 hx, Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rfl

theorem formMatrix_transport_map {x : z.G.CC} (hx : z.Cl x) :
    Matrix.of (z1.E (t.map x)) = transportFormMatrix t * (Matrix.of (z.E x)).map t.γ * (transportFormMatrix t)ᵀ := by
  ext j l
  apply mul_left_cancel₀ (io_chi_ne_zero₂ t)
  have h1 : ∀ i, z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
      ∑ k, (transportLatticeMatrix₂ t *ᵥ fun i => t.γ (z.eta x i k)) i * transportFormMatrix t l k := fun i =>
    congrFun (congrFun (chi_smul_eta_transport_map₂ t hT hx) i) l
  have h2 : z1.G.io (chi p t.y.σ) * z1.E (t.map x) j l =
      ∑ k, z1.G.frm (z1.c j) (transportLatticeMatrix₂ t *ᵥ fun i => t.γ (z.eta x i k)) * transportFormMatrix t l k := by
    simp only [Pt.E, GF.frm, Finset.mul_sum, Finset.sum_mul, mul_left_comm (z1.G.io (chi p t.y.σ)), h1, mul_assoc]
    exact Finset.sum_comm
  rw [Matrix.of_apply, h2, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [form_transportLatticeMatrix_mulVec, mul_assoc]; rfl

omit hT in
theorem eq_zero_of_transport_mul_eq_zero (η : Matrix (Fin M.h) (Fin (M.d + 1)) z.G.CC) (h : transportLatticeMatrix₂ t * η.map t.γ * (transportFormMatrix t)ᵀ = 0) : η = 0 := by
  obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix t
  obtain ⟨Q', h2⟩ := exists_left_inverse_transportLatticeMatrix t
  have := congrArg (fun m => Q' * m * N'ᵀ) h
  simp only [← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] at this
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one] at this
  ext i k
  exact (map_eq_zero t.γ).1 (congrFun (congrFun this i) k)

theorem at_transport_map_iff₂ {x : z.G.CC} (hx : z.Cl x) (y : Fin (M.d + 1) → z.G.CC) :
    z1.BlockHasPointAt (t.map x) (transportFormMatrix t *ᵥ fun j => t.γ (y j)) ↔ z.BlockHasPointAt x y := by
  have hE := formMatrix_transport_map t hT hx
  refine and_congr (not_congr ⟨fun h => eq_zero_of_transport_mul_eq_zero t (Matrix.of (z.eta x)) ?_, fun h => ?_⟩) ⟨fun h k => ?_, fun h l => ?_⟩
  · rw [← chi_smul_eta_transport_map₂ t hT hx, h]
    exact smul_zero _
  · have := chi_smul_eta_transport_map₂ t hT hx
    rw [h, show (Matrix.of (0 : Fin M.h → Fin (M.d + 1) → z.G.CC)).map t.γ = 0 from Matrix.map_zero _ (map_zero _),
      Matrix.mul_zero, Matrix.zero_mul] at this
    exact (smul_eq_zero.1 this).resolve_left (io_chi_ne_zero₂ t)
  · obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix t
    choose la hla using h
    have e1 : Matrix.of (z1.E (t.map x)) = vecMulVec (transportFormMatrix t *ᵥ fun j => t.γ (y j)) la :=
      Matrix.ext fun j l => (hla l j).trans (mul_comm _ _)
    have e2 := congrArg (fun m => N' * m * N'ᵀ) (hE.symm.trans e1)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at e2
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.vecMulVec_mul] at e2
    refine ⟨t.γ.symm ((la ᵥ* N'ᵀ) k), fun j => t.γ.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, mul_comm]
    exact congrFun (congrFun e2 j) k
  · choose la hla using h
    have e1 : (Matrix.of (z.E x)).map t.γ = vecMulVec (fun j => t.γ (y j)) fun k => t.γ (la k) :=
      Matrix.ext fun j l => by rw [Matrix.map_apply, Matrix.of_apply, hla, map_mul, mul_comm]; rfl
    rw [e1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at hE
    exact ⟨_, fun j => (congrFun (congrFun hE j) l).trans (mul_comm _ _)⟩

theorem visible_transportFormMatrix_mulVec {y : Fin (M.d + 1) → z.G.CC} (hy : z.IsVisiblePoint₂ y) : z1.IsVisiblePoint₂ (transportFormMatrix t *ᵥ fun j => t.γ (y j)) := by
  classical
  obtain ⟨h0, XX, hX, hne⟩ := hy
  refine ⟨fun h => h0 ?_, XX.image t.map, ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun x hx => ?_⟩, fun h => hne ?_⟩
  · obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix t
    have := congrArg (N' *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact funext fun j => (map_eq_zero t.γ).1 (congrFun this j)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact (towerClassLimits_transport_map_iff t hT u).2 (hX.1 u hu)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hx'
    rw [hX.2.1 u hu u' hu' ((eqv_transport_map_iff₂ t _ _).1 e)]
  · obtain ⟨u, rfl⟩ := transport_map_surjective₂ t x
    obtain ⟨u0, h1, h2⟩ := hX.2.2 u ((towerClassLimits_transport_map_iff t hT u).1 hx)
    exact ⟨_, Finset.mem_image_of_mem _ h1, (eqv_transport_map_iff₂ t _ _).2 h2⟩
  · refine eq_zero_of_transport_mul_eq_zero t (Matrix.of (z.etaAt XX y)) (Matrix.ext fun i l => ?_)
    have h1 := congrArg (z1.G.io (chi p t.y.σ) * ·) (congrFun (congrFun h i) l)
    simp only [Pi.zero_apply, mul_zero, Pt.etaAt, Finset.sum_filter] at h1
    rw [Finset.sum_image fun a _ b _ e => transport_map_injective₂ t e, Finset.mul_sum] at h1
    have h2 : (Matrix.of (z.etaAt XX y)).map t.γ =
        ∑ x ∈ XX, (if z.BlockHasPointAt x y then (z.m x : z1.G.CC) else 0) • (Matrix.of (z.eta x)).map t.γ := by
      ext i k
      simp only [Matrix.map_apply, Matrix.of_apply, Pt.etaAt, Finset.sum_filter, map_sum, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.zero_apply]
    refine (Finset.sum_congr rfl fun x hx => ?_).trans h1
    rw [Matrix.mul_smul, Matrix.smul_mul, ← chi_smul_eta_transport_map₂ t hT (hX.1 x hx), (hT X X1 M M1 z z1 t x).1]
    by_cases hc : z.BlockHasPointAt x y
    · rw [if_pos hc, if_pos ((at_transport_map_iff₂ t hT (hX.1 x hx) y).2 hc)]
      simp [mul_left_comm]
    · rw [if_neg hc, if_neg (mt (at_transport_map_iff₂ t hT (hX.1 x hx) y).1 hc)]
      simp

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl
variable {X : Ctx p} {A : Arith X.toBase} (Φ : Ap A)

theorem levelMatrix_preserves_exponent_blocks₂ (t : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ Φ.E0) : ∀ (l : ℕ) (i j : Φ.J l), Φ.N l e i j ≠ 0 → Φ.e t l i = Φ.e t l j
  | 0, i, j, _ => (Φ.e0 t i).trans (Φ.e0 t j).symm
  | l + 1, i, j, h => by
    by_cases hi : i ∈ Set.range (Φ.s l).ι <;> by_cases hj : j ∈ Set.range (Φ.s l).ι
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [levelMatrix_succ_iota_iota₂ _ l he] at h
      rw [Φ.eι, Φ.eι, levelMatrix_preserves_exponent_blocks₂ t he l i j h]
    · exact absurd (Φ.N_blk l e he i j (iff_of_true hi hj)) h
    · exact absurd (Φ.N_blk l e he i j (iff_of_false hi (not_not.2 hj))) h
    · exact Φ.same t l i j hi hj

theorem lat_approximant_levelMatrix (t l : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ Φ.E0) (y : Sym (Φ.M l) (Φ.M l)) (h1 : y.σ = gl e)
    (h2 : ∀ v ∈ Φ.V l, y.φ v = cj e v) : y.Lat (Φ.zt t l) (Φ.zt t l) (Φ.N l e) := by
  have hi : Φ.N l e * (Φ.N l e⁻¹).map (gl e • ·) = 1 := by
    rw [← levelMatrix_mul _ l he (inv_mem he), mul_inv_cancel]
    exact levelMatrix_inl_eq_one₃ _ l (one_mem _)
  refine ⟨Φ.N_int l e he, ⟨_, fun j i => (norm_padicAbsGalois_smul _ _).trans_le (Φ.N_int l _ (inv_mem he) j i), hi,
    mul_eq_one_comm.1 hi⟩, fun i a => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_mem_ab_eq₃ (Φ.M l) a
  rw [← y.hq v hv, h2 v hv, h1]
  change form (_ • _) _ = _ * ∑ j, _ * _ • form (_ • _) _
  simp only [form_smul, (Φ.N_eq l e he v hv).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : gl e • (p : ℂ_[p]) ^ Φ.e t l j = (p : ℂ_[p]) ^ Φ.e t l j := by
    rw [← Nat.cast_pow, padicAbsGalois_smul_natCast]
  by_cases h : Φ.N l e i j = 0
  · simp [h]
  · rw [padicAbsGalois_smul_mul₂, hp, levelMatrix_preserves_exponent_blocks₂ Φ t he l i j h]
    ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
end
