import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
open Filter Topology Function Z.K NumberField Set Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [NumberField k] {ι : ℂ →+* ℂ_[p]} {σ : k →+* ℂ} {w : Z.K.Pl k}

theorem padic_ext {A : Type} [NormedField A] (a b : ℚ_[p] →+* A) (ha : Continuous a) (hb : Continuous b) : a = b :=
  DFunLike.ext' ((Padic.denseRange_ratCast p).equalizer ha hb (funext fun _ => by simp))

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {C₀ : Type} [NormedField C₀] [NormedAlgebra (PadicAlgCl p) C₀] {B : P.Boundary p C₀} {Y : CMTypeData k p} {f g : ℕ} (T : FlipDat Y B f)

theorem closedEmb (e : K →ₐ[ℚ_[p]] ℂ_[p]) : IsClosedEmbedding e :=
  LinearMap.isClosedEmbedding_of_injective (f := e.toLinearMap) (LinearMap.ker_eq_bot.2 e.injective)

theorem neZero (hg : g ≠ 0) : NeZero (p ^ g - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hg hp.out.one_lt)⟩

theorem ς_root (hg : g ≠ 0) {ζ : C₀} (h : ζ ^ (p ^ g - 1) = 1) : B.ς ζ = ζ ^ p := by
  have := neZero (p := p) hg
  have : NeZero ((p ^ g - 1 : ℕ) : B.k) := ⟨by simp [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos), hg]⟩
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot B.k (p ^ g - 1)
  have : IsPrimitiveRoot (B.j (WittVector.teichmuller p u)) _ :=
    hu.map_of_injective (f := B.j.toMonoidHom.comp (WittVector.teichmuller p)) fun a b e => by_contra fun n =>
      ((WittVector.isUnit_of_coeff_zero_ne_zero (WittVector.teichmuller p a - WittVector.teichmuller p b)
        (by rw [← WittVector.constantCoeff_apply, map_sub]; exact sub_ne_zero.2 n)).map B.j).ne_zero (by rw [map_sub]; exact sub_eq_zero.2 e)
  obtain ⟨i, -, rfl⟩ := this.eq_pow_of_pow_eq_one h
  rw [map_pow, B.ς_j, pow_right_comm, ← map_pow B.j _ p, ← map_pow _ u p]
  congr 2; ext n; rw [WittVector.coeff_frobenius_charP]
  cases n <;> simp [-map_pow, hp.out.ne_zero]

variable (K g) in
structure Cyc where
  pb : PowerBasis ℚ_[p] K
  root : IsPrimitiveRoot pb.gen (p ^ g - 1)
  e : ℕ → K →ₐ[ℚ_[p]] ℂ_[p]
  norm : ∀ x, ‖e 0 x‖ = ‖x‖
  gen : ∀ n, e n pb.gen = e 0 pb.gen ^ p ^ n
  succ : ∀ n x, T.c (e (n + 1) x) = B.ς (T.c (e n x))
  eq_iff : ∀ n m, e n = e m ↔ n ≡ m [MOD g]

theorem cyc_of (hg : g ≠ 0) (pb : PowerBasis ℚ_[p] K) (root : IsPrimitiveRoot pb.gen (p ^ g - 1)) (a : K →ₐ[ℚ_[p]] ℂ_[p])
    (ha : ∀ x, ‖a x‖ = ‖x‖) : Nonempty (Cyc K g T) := by
  have r := root.map_of_injective (f := a) a.injective
  have k : ∀ n (Q : ℚ_[p][X]), T.c (aeval (a pb.gen ^ p ^ (n + 1)) Q) = B.ς (T.c (aeval (a pb.gen ^ p ^ n) Q)) := fun n Q => by
    have c := (AddMonoidHomClass.isometry_of_norm _ T.norm_c).continuous.comp (continuous_algebraMap ℚ_[p] ℂ_[p])
    rw [← B.ς.coe_toRingHom, aeval_def, aeval_def, hom_eval₂, hom_eval₂, hom_eval₂, pow_succ, pow_mul, map_pow]
    exact congrArg₂ Q.eval₂ (padic_ext _ _ c ((AddMonoidHomClass.isometry_of_norm _ B.norm_ς).continuous.comp c))
      (ς_root hg (by rw [← map_pow, pow_right_comm, r.1]; simp)).symm
  have z : ∀ n, aeval (a pb.gen ^ p ^ n) (minpoly ℚ_[p] pb.gen) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact T.c.injective (by rw [k, ih]; simp)
  have e0 : pb.lift _ (z 0) = a := pb.algHom_ext (by simp)
  refine ⟨pb, root, fun n => pb.lift _ (z n), by rwa [e0], by simp, fun n x => ?_, fun n m => ?_⟩
  · obtain ⟨Q, rfl⟩ := pb.exists_eq_aeval' x
    rw [pb.lift_aeval, pb.lift_aeval, k]
  have md : ∀ n, pb.lift _ (z n) pb.gen = a pb.gen ^ p ^ (n % g) := fun n => by
    have : IsPeriodicPt (· ^ p) g (a pb.gen) := by
      rw [IsPeriodicPt, pow_iterate, IsFixedPt, ← pow_sub_one_mul (pow_ne_zero _ hp.out.ne_zero), r.1, one_mul]
    simpa using (this.iterate_mod_apply n).symm
  have lt : ∀ n, p ^ (n % g) < p ^ g - 1 := fun n => by
    have : p ^ (n % g) * 7 ≤ p ^ g := (Nat.mul_le_mul_left _ T.seven).trans (Nat.pow_le_pow_right hp.out.pos (Nat.mod_lt n (by omega)))
    have := pow_pos hp.out.pos (n % g); omega
  exact ⟨fun e => Nat.pow_right_injective hp.out.two_le (r.pow_inj (lt n) (lt m) (by rw [← md, ← md, e])),
    fun e : _ = _ => pb.algHom_ext (by rw [md, md, e])⟩

open IntermediateField in
theorem exists_cyc (hg : g ≠ 0) : ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E), Nonempty (Cyc E g T) := by
  have := neZero (p := p) hg
  obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ g - 1)
  have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) t
  have := adjoin.finiteDimensional i
  exact ⟨_, this, cyc_of (K := ℚ_[p]⟮t⟯) T hg (adjoin.powerBasis i) (IsPrimitiveRoot.coe_submonoidClass_iff.1 ht)
    ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp (val _)) fun x => PadicComplex.norm_extends p x.1⟩

theorem τ_eq_iff (u) (n m) : T.τ u n = T.τ u m ↔ n ≡ m [MOD f] := by
  cases u
  · rw [T.conj, T.conj]; exact star_inj.trans (T.eq_iff _ _)
  · exact T.eq_iff _ _

variable {T} (U : Cyc K g T)

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
