import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
import ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
noncomputable section
namespace ArtinSoluble.D.FamilyExistence₇
open Lines Matrix Polynomial

section
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n]

theorem reflect_at_one (N : ℕ) : ∀ Q : A[X], Q.natDegree ≤ N →
    (Q.reflect N).eval 1 = Q.eval 1 ∧ (Q.reflect N).derivative.eval 1 + Q.derivative.eval 1 = N * Q.eval 1 := by
  refine induction_with_natDegree_le _ N (by simp) (fun k a _ h => ?_) fun f g _ _ hf hg => ?_
  · simp [revAt_le h, derivative_X_pow, Nat.cast_sub h]; ring
  · simp only [reflect_add, derivative_add, eval_add]
    exact ⟨by rw [hf.1, hg.1], by linear_combination hf.2 + hg.2⟩

theorem charpolyRev_eq [Nontrivial A] (M : Matrix n n A) : M.charpolyRev = M.charpoly.reflect (Fintype.card n) := by
  rw [← reverse_charpoly, reverse, charpoly_natDegree_eq_dim]

theorem det_ne_zero {κ : Type} [Field κ] {M : Matrix n n κ} (h : M.charpoly.derivative.eval 1 ≠ 0) {ℓ e : n → κ} (h1 : ℓ ᵥ* M = ℓ)
    (h2 : M *ᵥ e = e) (h3 : ℓ ⬝ᵥ e = 1) : (M - 1 + vecMulVec e ℓ).det ≠ 0 := fun d => by
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec] at hx
  have k : ℓ ⬝ᵥ x = 0 := by simpa [dotProduct_mulVec, h1, h3] using congrArg (ℓ ⬝ᵥ ·) hx
  have le := LinearMap.finrank_eigenspace_le (toLin' M) 1
  rw [charpoly_toLin'] at le
  have : κ ∙ e = Module.End.eigenspace (toLin' M) 1 := Submodule.eq_of_le_of_finrank_le (by simpa using h2) (by
    rw [finrank_span_singleton (by rintro rfl; simp at h3)]
    exact le.trans (not_lt.1 fun l => h ((one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).1 l).2))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (show x ∈ κ ∙ e by rw [this]; simpa [k, sub_eq_zero] using hx)
  exact x0 (by rw [show a = 0 by simpa [h3] using k, zero_smul])

theorem exists_line [Finite (MaximalSpectrum A)] {M : Matrix n n A} (h0 : M.charpoly.eval 1 = 0) (h1 : IsUnit (M.charpoly.derivative.eval 1)) :
    ∃ ℓ, IsLineMat 1 M ℓ 0 0 := by
  let _ := fun m : MaximalSpectrum A => Ideal.Quotient.field m.asIdeal
  let π (m : MaximalSpectrum A) := Ideal.Quotient.mk m.asIdeal
  have un : ∀ a, (∀ m, π m a ≠ 0) → IsUnit a := fun a h => by_contra fun n =>
    let ⟨m, hm, k⟩ := exists_max_ideal_of_mem_nonunits n; h ⟨m, hm⟩ (Ideal.Quotient.eq_zero_iff_mem.2 k)
  have crt : ∀ x : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal, ∃ a, ∀ m, π m a = x m :=
    Ideal.pi_quotient_surjective fun _ _ h => Ideal.isCoprime_of_isMaximal (mt MaximalSpectrum.ext h)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 h0
  have e1 : M * aeval M Q = aeval M Q := by simpa [hQ, sub_mul, sub_eq_zero] using M.aeval_self_charpoly
  have e2 : aeval M Q * M = aeval M Q := by simpa only [map_mul, aeval_X, e1] using congrArg (aeval M) (mul_comm Q X)
  have ne : ∀ m, ∃ i j, π m (aeval M (Q * Q) i j) ≠ 0 := fun m => by
    by_contra! h
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 (((M.map (π m)).eval_charpoly 1).symm.trans (by rw [charpoly_map, eval_one_map, h0, map_zero]))
    rw [_root_.map_one, sub_mulVec, one_mulVec, sub_eq_zero] at hx
    obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q * Q) (a := 1)
    have e := congrArg (fun P => (π m).mapMatrix (aeval M P) *ᵥ x) (hS.trans (mul_comm _ _))
    have u : π m (Q.eval 1) ≠ 0 := by simpa [hQ] using (h1.map (π m)).ne_zero
    have c : ∀ a, (π m).mapMatrix (aeval M (C a)) *ᵥ x = π m a • x := fun a => by simp [algebraMap_eq_diagonal]
    simp only [_root_.map_sub, show (π m).mapMatrix (aeval M (Q * Q)) = 0 from Matrix.ext h, sub_mulVec, c] at e
    rw [_root_.map_mul, _root_.map_mul, ← mulVec_mulVec, _root_.map_sub, _root_.map_sub, sub_mulVec, c] at e
    simp [← hx, u, x0] at e
  rw [_root_.map_mul] at ne
  generalize aeval M Q = E at *
  choose i j hij using ne
  choose u hu using fun k => crt fun m => if k = i m then 1 else 0
  choose v hv using fun k => crt fun m => if k = j m then 1 else 0
  obtain ⟨a, ha⟩ := (un (u ⬝ᵥ (E * E) *ᵥ v) fun m => by simpa [dotProduct, mulVec, hu, hv] using hij m).exists_left_inv
  obtain ⟨ℓ, e, k1, k2, k3⟩ : ∃ ℓ e, ℓ ᵥ* M = ℓ ∧ M *ᵥ e = e ∧ ℓ ⬝ᵥ e = 1 :=
    ⟨u ᵥ* E, E *ᵥ (a • v), by simp [e2], by simp [e1], by rwa [← dotProduct_mulVec, mulVec_mulVec, mulVec_smul, dotProduct_smul]⟩
  refine ⟨ℓ, by simp, by simpa using k1, e, k3, (isUnit_iff_isUnit_det _).2 (un _ fun m => ?_)⟩
  rw [RingHom.map_det, add_zero, one_smul, _root_.map_add, _root_.map_sub, _root_.map_one]
  exact det_ne_zero (M := M.map (π m)) (ℓ := π m ∘ ℓ) (e := π m ∘ e) (by rw [charpoly_map, derivative_map, eval_one_map]; exact (h1.map _).ne_zero)
    (_root_.funext fun i => by rw [← RingHom.map_vecMul, k1]; rfl) (_root_.funext fun i => by rw [← RingHom.map_mulVec, k2]; rfl)
    (by rw [← RingHom.map_dotProduct, k3, _root_.map_one])

variable {G B : Type} [Group G] [CommRing B]

theorem charpoly_eq [Nontrivial B] {ρ : Det G n A} {f : A →+* B} {r : G →* Matrix n n B} (h : ρ.map f = .of r) (g) :
    (r g).charpoly = ((ρ.poly g).reflect (Fintype.card n)).map f := by
  rw [← reflect_map, ← Det.map_poly, h, Det.of_poly, charpolyRev_eq, reflect_reflect]

structure RegAt (ρ : Det G n A) (U : Subgroup G) (φ : G) (𝔭 : Ideal A) : Prop where
  irred : ρ.IrreducibleAt U 𝔭
  root : ((ρ.poly φ).reflect (Fintype.card n)).eval 1 ∈ 𝔭
  simple : ((ρ.poly φ).reflect (Fintype.card n)).derivative.eval 1 ∉ 𝔭

theorem RegAt.of_rep {κ ι : Type} [Field κ] [Fintype ι] {ρ : Det G n A} {f : A →+* κ} {r : G →* Matrix n n κ} (h : ρ.map f = .of r)
    {U : Subgroup G} {g : ι → G} (hg : ∀ i, g i ∈ U) (hi : LinearIndependent κ fun i => r (g i))
    (hc : Fintype.card ι = Fintype.card n * Fintype.card n) {φ : G} (hφ : (r φ).charpoly.rootMultiplicity 1 = 1) :
    RegAt ρ U φ (RingHom.ker f) := by
  have ne := (r φ).charpoly_monic.ne_zero
  have a := (rootMultiplicity_pos ne).1 (one_pos.trans_eq hφ.symm)
  have b := fun b => ((one_lt_rootMultiplicity_iff_isRoot ne).2 ⟨a, b⟩).ne' hφ
  simp only [charpoly_eq h, IsRoot, derivative_map, eval_one_map] at a b
  exact ⟨Det.irreducibleAt_of_span h (eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun i => Set.mem_image_of_mem r (hg i)))
    (hi.span_eq_top_of_card_eq_finrank' (by simp [hc, Module.finrank_matrix]))), a, b⟩
end

variable {p : ℕ} [Fact p.Prime] {D : Fields p} (Y : Rings D) [hP : Y.𝔓.IsPrime]

end ArtinSoluble.D.FamilyExistence₇
