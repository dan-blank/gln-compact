import Functoriality.SmallRank.Assembly.GaloisComparison.AdequacyIrreducibility
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.PoitouTateCriterion

open scoped Matrix NumberField

namespace GaloisComparison
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

theorem map_center {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    (Subgroup.center A).map (e : A →* B) = Subgroup.center B := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  refine (Subgroup.mem_map_iff_mem e.injective).trans ?_
  simp only [Subgroup.mem_center_iff]
  exact ⟨fun h g => by obtain ⟨z, rfl⟩ := e.surjective g; rw [← map_mul, h, map_mul],
    fun h g => e.injective (by rw [map_mul, h, map_mul])⟩

theorem fin_im {m l : ℕ} [Fact l.Prime] {k : Fld} (hk : FiniteDimensional ℚ k) {R : Rep m (Ol l)}
    (hr : IsRep (Gal k) R) {Γ : Subgroup (GL (Fin m) (kl l))}
    (hΓ : (Γ : Set (GL (Fin m) (kl l))) = red R '' Gal k) : Finite Γ := by
  let ρ : Gal k →* GL (Fin m) (kl l) :=
    MonoidHom.mk' (fun g => red R g) fun a b => hr.1.red a a.2 b b.2
  obtain ⟨M, hM, hk⟩ := exists_ker hk hr
  have : Finite (G ⧸ Gal M) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal M)
  have : (Gal M).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal M).subgroupOf _)
    fun g hg => (hk g hg).2
  have : Γ = ρ.range := SetLike.coe_injective (hΓ.trans (Set.image_eq_range _ _))
  rw [this]
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv

theorem alg_kl {l : ℕ} [Fact l.Prime] (c : kl l) :
    ∃ p : Polynomial (ZMod l), p.Monic ∧ p.eval₂ (ZMod.castHom (dvd_refl l) (kl l)) c = 0 := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
  have hi : IsIntegral ℚ_[l] (x : Ql l) := Algebra.IsIntegral.isIntegral _
  have hc := (spectralValue_le_one_iff (minpoly.monic hi)).1 (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2)
  obtain ⟨p, e, -, hp⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (f := PadicInt.Coe.ringHom (p := l)) (p := minpoly ℚ_[l] (x : Ql l)) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
      ⟨⟨_, hc n⟩, rfl⟩) (minpoly.monic hi)
  let j : ℤ_[l] →+* Ol l := ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict _
    fun a => mem_padicClosureIntegers_iff_norm_le_one₂.2 ((norm_algebraMap' _ _).trans_le a.2)
  have h0 : p.eval₂ j x = 0 := by
    refine Subtype.val_injective ?_
    have := Polynomial.hom_eval₂ p j (Ol l).subtype x
    refine this.trans ?_
    have h := minpoly.aeval ℚ_[l] (x : Ql l)
    rw [← e, Polynomial.aeval_def, Polynomial.eval₂_map] at h
    exact h
  refine ⟨p.map PadicInt.toZMod, hp.map _, ?_⟩
  have hj : (ZMod.castHom (dvd_refl l) (kl l)).comp PadicInt.toZMod =
      (IsLocalRing.residue (Ol l)).comp j := by
    ext a
    have h1 := PadicInt.toZMod_spec a
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h1
    have := res_zero (x := j (a - ZMod.cast (PadicInt.toZMod a)))
      ((norm_algebraMap' (Ql l) ((a - ZMod.cast (PadicInt.toZMod a) : ℤ_[l]) : ℚ_[l])).trans_lt h1)
    rw [map_sub, map_sub, sub_eq_zero] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, this, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.cast_eq_val, map_natCast, map_natCast]
  rw [Polynomial.eval₂_map, hj, ← Polynomial.hom_eval₂, h0, map_zero]

theorem fin_order_kl {l : ℕ} [hl : Fact l.Prime] (c : (kl l)ˣ) :
    ∃ n : ℕ, n.Coprime l ∧ c ^ n = 1 := by
  let _ : Algebra (ZMod l) (kl l) := (ZMod.castHom (dvd_refl l) (kl l)).toAlgebra
  have : Algebra.IsIntegral (ZMod l) (kl l) := ⟨alg_kl⟩
  let e : kl l →ₐ[ZMod l] AlgebraicClosure (ZMod l) := IsAlgClosed.lift
  obtain ⟨n, a, b⟩ := fin_order (Units.map (e : kl l →* AlgebraicClosure (ZMod l)) c)
  refine ⟨n, a, Units.ext (e.injective ?_)⟩
  simpa using congrArg Units.val b

open Matrix.GeneralLinearGroup in
theorem step8kl {l h m : ℕ} [hl : Fact l.Prime] (F : GL (Fin m) (kl l) →* GL (Fin m) (kl l))
    (N Γ Γ₀ : Subgroup (GL (Fin m) (kl l))) (hh : 0 < h) (hm : 0 < m)
    (hF : (∀ g, (F g).val = g.val.map (· ^ l ^ h)) ∨ ∀ g, (F g).val = (g⁻¹.val.map (· ^ l ^ h))ᵀ)
    (hN : N = F.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker) (h1 : ⁅N, N⁆ = N)
    (h2 : ⁅F.eqLocus (MonoidHom.id _), F.eqLocus (MonoidHom.id _)⁆ = N)
    (hirr : ∀ W : Submodule (kl l) (Fin m → kl l), (∀ g ∈ N, ∀ w ∈ W, g.val *ᵥ w ∈ W) →
      W = ⊥ ∨ W = ⊤) (hfin : Finite Γ) :
    Γ₀ ≤ Γ → (∀ g ∈ Γ, ∀ h ∈ Γ₀, g * h * g⁻¹ ∈ Γ₀) → N ≤ Γ₀ ⊔ Subgroup.center _ →
    Γ₀ ≤ F.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ →
    ⁅Γ, Γ⁆ = N ∧ (N.relIndex Γ).Coprime l := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hq : 1 < l ^ h := Nat.one_lt_pow hh.ne' hl.out.one_lt
  refine step8 _ F N Γ Γ₀ l hl.out hfin h1 h2 (fun d hd => ?_) (fun d hd => ?_) (fun d hd => ?_)
    (fun g hg => ?_)
  · obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' d.val)
    have := (hirr (Module.End.eigenspace (Matrix.toLin' d.val) c) fun g hg w hw => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw ⊢
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← Subgroup.mem_centralizer_iff.1 hd g hg,
        Units.val_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]).resolve_left hc
    refine mem_center_iff_val_mem_range_scalar.2 ⟨c, Matrix.toLin'.injective ?_⟩
    refine LinearMap.ext fun w => ?_
    rw [Module.End.mem_eigenspace_iff.1 (this.ge Submodule.mem_top : w ∈ _)]
    ext i; simp [Matrix.mulVec_diagonal]
  · rw [center_eq_range_scalar] at hd ⊢
    obtain ⟨c, rfl⟩ := hd
    have hmap : ∀ z : (kl l)ˣ, (scalar (Fin m) z).val.map (· ^ l ^ h) =
        (scalar (Fin m) (z ^ l ^ h)).val := fun z => by
      ext i j; by_cases e : i = j <;> simp [scalar, e, Matrix.diagonal_pow, hl.out.ne_zero]
    have root : ∀ n : ℕ, 0 < n → ∀ c : (kl l)ˣ, ∃ z, z ^ n = c :=
      fun n hn c => by
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c.1 hn
        exact ⟨Units.mk0 z (by rintro rfl; exact c.ne_zero (by rw [← hz, zero_pow hn.ne'])),
          Units.ext hz⟩
    rcases hF with hF | hF
    · obtain ⟨z, hz⟩ := root (l ^ h - 1) (by omega) c
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [show F (scalar _ z) = scalar _ (z ^ l ^ h) from Units.ext (by rw [hF, hmap]),
        ← map_inv, ← map_mul, ← hz, inv_mul_eq_div, pow_sub _ hq.le, pow_one, div_eq_mul_inv]
    · obtain ⟨z, hz⟩ := root (l ^ h + 1) (by omega) c⁻¹
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [show F (scalar _ z) = scalar _ (z⁻¹ ^ l ^ h) from Units.ext (by
          rw [hF, ← map_inv, hmap]; exact Matrix.diagonal_transpose _),
        ← map_inv, ← map_mul, ← pow_succ', inv_pow, hz, inv_inv]
  · rw [center_eq_range_scalar] at hd
    obtain ⟨c, rfl⟩ := hd
    obtain ⟨n, a, b⟩ := fin_order_kl c
    exact ⟨n, a, by rw [← map_pow, b, map_one]⟩
  · obtain ⟨n, a, b⟩ := fin_order_kl (det g)
    exact ⟨n, a, hN ▸ ⟨pow_mem (show g ∈ F.eqLocus (MonoidHom.id _) from hg) n,
      (by rw [map_pow, b] : det (g ^ n) = 1)⟩⟩


end GaloisComparison
