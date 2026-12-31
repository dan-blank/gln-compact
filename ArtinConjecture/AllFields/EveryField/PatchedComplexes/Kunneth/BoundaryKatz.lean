import ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryZeta
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
import ArtinConjecture.AllFields.EveryField.Operators.FaceKatz
import ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CommutingMaps
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.Bd.CentralCharacter₄
open _root_.ArtinAllFields.Zeta (kernel)
variable {p : ℕ} [Fact p.Prime] (n n' : ℕ) [NeZero n] [NeZero n'] {K W : Type} [Field K] [NumberField K] [CommRing W] [Algebra ℤ_[p] W]

theorem Oper.hasBd_katz {X : Side p K} (κ : X.KroneckerData W) : ∃ (w : W) (u : Bool → ℤ_[p]ˣ), ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : W →+* R), IsNilpotent (p : R) →
    IsUnit (φ w) ∧ ∀ b 𝒵₁ 𝒵₂ S T, IsLev p T → S ⊆ T → ∀ la len (la₁ la₂ : ℕ → (Af K)ˣ → R), IsClassFn T la → (∀ a, IsClassFn T (la₁ a) ∧ IsClassFn T (la₂ a)) →
    (∀ x y, la (x * y) = ∑ a ∈ .range len, la₁ a x * la₂ a y) → (Oper.zeta X S T (φ ∘ kernel κ (n + n') (n + n') ·) la).HasBd b 𝒵₁ 𝒵₂ len
      (fun a => ((u b).val • φ w) • Oper.zeta X S T (φ ∘ kernel κ n n ·) (la₁ a)) fun a => Oper.zeta X S T (φ ∘ kernel κ n' n' ·) (la₂ a) := by
  choose u B using Oper.hasBd_zeta X n n'
  obtain ⟨w, s, H⟩ := EF.Op.isFace_katz κ
  refine ⟨w (n * n'), fun b => u b * (cond b (s n n') (s n' n)).map (Int.castRingHom ℤ_[p]).toMonoidHom, fun R _ _ φ nil => ?_⟩
  let ψ : W →ₐ[ℤ_[p]] R := ⟨φ, EndMap.map_padic nil φ⟩
  obtain ⟨un, H⟩ := H R ψ nil
  refine ⟨un _, fun b 𝒵₁ 𝒵₂ S T lev le la len la₁ la₂ hl cl sum => ?_⟩
  have tw {la : (Af K)ˣ → R} (h : IsClassFn T la) : EF.Op.IsTwFn T 1 la := ⟨h.1, by simpa using h.2, h.3⟩
  let r : R := (cond b (s n n') (s n' n)).val * φ (w (n * n'))
  rw [show (u b * (cond b (s n n') (s n' n)).map (Int.castRingHom ℤ_[p]).toMonoidHom).val • φ (w (n * n')) = (u b).val • r by simp [r, Algebra.smul_def, mul_assoc]]
  refine B b R Unit S T 1 (fun N _ => (φ ∘ kernel κ N N ·)) (fun _ => 1) (fun U => U.indicator (fun _ => r) ()) le continuous_const (by simp)
    (fun _ _ _ _ d => congrFun (Set.indicator_union_of_disjoint d _) _) ?_ 1 1 𝒵₁ 𝒵₂ (.const _) (fun _ => ⟨.inl rfl, .inl rfl⟩) la len la₁ la₂
    (fun N _ => ⟨lev, nil, cocycle_map (ArtinAllFields.Zeta.isKernel κ N N) ψ, tw hl⟩) (fun a => ⟨tw (cl a).1, tw (cl a).2⟩) r fun x y => ?_
  · cases b
    · have := H n' n T
      rw [Nat.mul_comm] at this; exact this
    · exact H n n' T
  · simp only [Prod.fst_one, Prod.snd_one, one_pow, div_one, Pi.one_apply, Units.val_one, one_mul, ← sum]
    exact integ_mass (K := K) r fun _ => la (x * y)

end ArtinAllFields.EF.Sh
