import Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Matrix
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace GammaCaseSystemMember
open SystemCharacterData
variable {S : Sys} {F k M : Fld} {t v : S.E} {b b' : ℤ} {c : G} {δ δ' : M} {χ : G → M} {n : ℕ} {l : ℕ} [Fact l.Prime]
def U (F : Fld) (v : S.E) (g : G) : S.E := if g ∈ Gal F then 1 else v
def ka (F : Fld) (c : G) (δ' : M) (χ : G → M) (g : G) : M := if g ∈ Gal F then χ g else χ (c * g) * δ'⁻¹
def A0 (F : Fld) (v : S.E) (l : ℕ) [Fact l.Prime] (g : G) : SquareMatrix₄ 4 ℤ_[l] := S.τ l (U F v g) * (S.ρ l g).val
structure IsSystemMemberAt (F : Fld) (t v : S.E) (b : ℤ) (c : G) (δ δ' : M) (χ : G → M) (lam : M →+* ℚ_[l]) (β : ℤ_[l]) (κ : G → ℤ_[l])
    (j : Matrix (Fin 4) (Fin 2) ℤ_[l]) (p : Matrix (Fin 2) (Fin 4) ℤ_[l]) (s : G →* SquareMatrix₄ 2 ℤ_[l]) : Prop where
  hβ : (β : ℚ_[l]) = lam δ
  hκ : ∀ g, (κ g : ℚ_[l]) = lam (ka F c δ' χ g)
  bb : β ^ 2 = b
  pj : p * j = 1
  jp : (2 * β) • (j * p) = β • (1 : SquareMatrix₄ 4 ℤ_[l]) + S.τ l t
  tj : S.τ l t * j = β • j
  eq : ∀ g, (κ g • A0 F v l g) * j = j * s g

theorem mem_bot (g : G) : g ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx; exact g.commutes q

theorem two (q : IsQuadraticExtensionFld ⊥ F) (g h : G) : g ∉ Gal F → h ∉ Gal F → g * h ∈ Gal F := q.two _ (mem_bot _) _ (mem_bot _)

theorem rmul (o : S.SystemConsequences) (g h : G) : (S.ρ l (g * h)).val = (S.ρ l g).val * (S.ρ l h).val := by
  rw [o.hom l g trivial h trivial]; rfl

theorem system_rho_one (o : S.SystemConsequences) : (S.ρ l 1).val = 1 := by
  have := o.hom l 1 trivial 1 trivial
  rw [mul_one, left_eq_mul] at this; rw [this]; rfl

theorem lift {z : ℚ_[l]} {m : ℕ} (hm : 0 < m) {w : ℤ} (h : z ^ m = w) : ∃ y : ℤ_[l], (y : ℚ_[l]) = z :=
  ⟨⟨z, (pow_le_one_iff_of_nonneg (norm_nonneg z) hm.ne').1 (by rw [← norm_pow, h]; exact Padic.norm_int_le_one w)⟩, rfl⟩

theorem tA (o : S.SystemConsequences) (D : QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n) (g : G) : S.τ l t * A0 F v l g = A0 F v l g * S.τ l t := by
  have := o.eqv l g t
  unfold A0 U
  split_ifs with h
  · rw [D.pos g h] at this; simpa using this
  · rw [D.neg g h] at this
    rw [mul_assoc, ← this, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_neg, D.vt, neg_neg]

theorem con (o : S.SystemConsequences) (D : QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n) (lam : M →+* ℚ_[l]) (hu : IsUnit ((2 * b * b' : ℤ) : ℤ_[l])) :
    ∃ β κ j p s, IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s := by
  have inj : Function.Injective ((↑) : ℤ_[l] → ℚ_[l]) := Subtype.val_injective
  have cc := TotallyRealModularity.SmoothingRotationAverages.cc_sq D.cc
  obtain ⟨β, hβ⟩ := lift (z := lam δ) two_pos (w := b) (by rw [← map_pow, D.dd, map_intCast])
  obtain ⟨γ, hγ⟩ := lift (z := lam δ') two_pos (w := b') (by rw [← map_pow, D.dd', map_intCast])
  choose x hx using fun g => lift (z := lam (χ g)) D.n0 (w := 1) (by rw [← map_pow, D.pw]; simp)
  have bb : β ^ 2 = b := inj (by push_cast; rw [hβ, ← map_pow, D.dd, map_intCast])
  have gg : γ ^ 2 = b' := inj (by push_cast; rw [hγ, ← map_pow, D.dd', map_intCast])
  push_cast at hu
  rw [← bb, ← gg] at hu
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  have hγ' : (u * (2 * β ^ 2 * γ)) * γ = 1 := by rw [← hu]; ring
  have hβ' : (u * (β * γ ^ 2)) * (2 * β) = 1 := by rw [← hu]; ring
  generalize u * (2 * β ^ 2 * γ) = γ' at hγ'
  generalize u * (β * γ ^ 2) = β' at hβ'
  have tt : S.τ l t * S.τ l t = (β ^ 2) • 1 := by rw [← map_mul, D.st.2.1, bb, map_intCast, ← zsmul_one, Int.cast_smul_eq_zsmul]
  have vv : S.τ l v * S.τ l v = (γ ^ 2) • 1 := by rw [← map_mul, D.sv.2.1, gg, map_intCast, ← zsmul_one, Int.cast_smul_eq_zsmul]
  obtain ⟨j, p, pj, jp⟩ := split (β' • (β • (1 : SquareMatrix₄ 4 ℤ_[l]) + S.τ l t))
    (by simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, tt, one_mul, mul_one]
        match_scalars <;> [linear_combination (β' * β) * hβ'; linear_combination β' * hβ'])
    (by simp only [trace_smul, trace_add, D.st.2.2, trace_one, smul_eq_mul, Fintype.card_fin]
        push_cast; linear_combination 2 * hβ')
  have pr : ∀ B : Matrix (Fin 4) (Fin 2) ℤ_[l], S.τ l t * B = β • B → j * (p * B) = B := fun B h => by
    rw [← Matrix.mul_assoc, jp, Matrix.smul_mul, Matrix.add_mul, h, Matrix.smul_mul, Matrix.one_mul]
    match_scalars; linear_combination hβ'
  have tj : S.τ l t * j = β • j := by
    have : S.τ l t * (j * p) = β • (j * p) := by
      simp only [jp, mul_smul_comm, mul_add, tt, mul_one]
      match_scalars <;> ring
    rw [← Matrix.mul_one j, ← pj, ← Matrix.mul_assoc j, ← Matrix.mul_assoc, this, Matrix.smul_mul]
  let κ : G → ℤ_[l] := fun g => if g ∈ Gal F then x g else x (c * g) * γ'
  have hκ : ∀ g, (κ g : ℚ_[l]) = lam (ka F c δ' χ g) := fun g => by
    simp only [κ, ka]
    split_ifs
    · exact hx g
    · rw [map_mul, map_inv₀, ← hγ, ← hx, PadicInt.coe_mul, eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg _ hγ' :
        (γ' : ℚ_[l]) * γ = 1)]
  have xm : ∀ g ∈ Gal F, ∀ h ∈ Gal F, x (g * h) = x g * x h := fun g hg h hh =>
    inj (by push_cast; rw [hx, hx, hx, D.hom g hg h hh, map_mul])
  have x1 : x 1 = 1 := inj (by rw [hx, (D.triv 1 (one_mem _)).1]; simp)
  have tb : ∀ g, S.τ l t * (A0 F v l g * j) = β • (A0 F v l g * j) := fun g => by
    rw [← Matrix.mul_assoc, tA o D, Matrix.mul_assoc, tj, Matrix.mul_smul]
  let s : G → SquareMatrix₄ 2 ℤ_[l] := fun g => κ g • (p * (A0 F v l g * j))
  have sm : ∀ g h, s g * s h = (κ g * κ h) • (p * (A0 F v l g * A0 F v l h * j)) := fun g h => by
    simp only [s, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, pr _ (tb h), smul_smul, mul_comm]
  have vc : S.τ l v * (S.ρ l c).val = (S.ρ l c).val * S.τ l v := by simpa [D.cv] using o.eqv l c v
  have s1 : s 1 = 1 := by simp [s, κ, A0, U, x1, system_rho_one o, pj]
  have hom := ext_hom (Gal F) c s cc D.cF (two D.qd) (fun g h hh => by
      rw [sm]
      by_cases hg : g ∈ Gal F
      · simp [s, κ, A0, U, hg, hh, mul_mem hg hh, xm g hg h hh, rmul o]
      · have : g * h ∉ Gal F := fun e => hg ((mul_mem_cancel_right hh).1 e)
        simp only [s, κ, A0, U, if_neg hg, if_pos hh, if_neg this, ← mul_assoc, xm _ (two D.qd _ _ D.cF hg) h hh, rmul o,
          map_one, mul_one, mul_right_comm _ γ'])
    (by
      have : A0 F v l c * A0 F v l c = (γ ^ 2) • 1 := by
        simp only [A0, U, if_neg D.cF]
        rw [mul_assoc, ← mul_assoc (S.ρ l c).val, ← vc, mul_assoc, ← rmul o, cc, system_rho_one o, mul_one, vv]
      rw [sm, this, s1]
      simp only [κ, if_neg D.cF, cc, x1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, pj]
      match_scalars; linear_combination (γ' * γ + 1) * hγ')
    (fun g hg => by
      obtain ⟨m, a, y, m0, e1, e2⟩ := D.rel g hg
      have h1 : g * c ∉ Gal F := fun e => D.cF ((mul_mem_cancel_left hg).1 e)
      have h2 : c * g * c ∈ Gal F := by rw [mul_assoc]; exact two D.qd _ _ D.cF h1
      have e3 : m * x (c * g * c) = x g * (a + y * β) := inj (by
        push_cast; rw [hx, hx, hβ]; simpa using congrArg lam e2)
      have e4 : A0 F v l c * A0 F v l (c * g * c) = A0 F v l (g * c) := by
        simp only [A0, U, if_neg D.cF, if_neg h1, if_pos h2, map_one, one_mul]
        rw [mul_assoc, ← rmul o, mul_assoc c g, ← mul_assoc c c, cc, one_mul]
      have e5 : (m : ℤ_[l]) • (A0 F v l g * A0 F v l c) =
          (a : ℤ_[l]) • A0 F v l (g * c) + (y : ℤ_[l]) • (S.τ l t * A0 F v l (g * c)) := by
        simp only [A0, U, if_neg D.cF, if_neg h1, if_pos hg, map_one, one_mul, Int.cast_smul_eq_zsmul]
        rw [← mul_assoc, ← o.eqv, mul_assoc, ← rmul o, ← smul_mul_assoc, ← map_zsmul, e1]
        simp [add_mul, mul_assoc]
      refine smul_right_injective _ (Int.cast_ne_zero.2 m0 : (m : ℤ_[l]) ≠ 0) ?_
      simp only [sm, e4]
      rw [smul_comm, ← Matrix.mul_smul, ← Matrix.smul_mul (m : ℤ_[l]), e5, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, tb]
      simp only [κ, if_pos hg, if_pos h2, Matrix.mul_add, Matrix.mul_smul]
      match_scalars; linear_combination -(if c ∈ Gal F then x c else x (c * c) * γ') * e3)
  refine ⟨β, κ, j, p, ⟨⟨s, s1⟩, hom⟩, hβ, hκ, bb, pj, ?_, tj, fun g => ?_⟩
  · rw [jp, smul_smul, mul_comm, hβ', one_smul]
  · show _ = j * s g
    simp only [s]
    rw [Matrix.mul_smul, pr _ (tb g), Matrix.smul_mul]

end GammaCaseSystemMember
end AbelianSurfaceModularity
end
end
