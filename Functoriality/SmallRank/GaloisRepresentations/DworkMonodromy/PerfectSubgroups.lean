import Mathlib
import Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
section

open scoped commutatorElement

namespace DworkFamily.M.PerfectSubgroupSoluble

section grp
variable {G : Type*} [Group G]

theorem mem_mul_of_sup {A T : Subgroup G} (hTn : ∀ b ∈ T, ∀ a ∈ A, b * a * b⁻¹ ∈ A) {w : G}
    (hw : w ∈ A ⊔ T) : ∃ a ∈ A, ∃ b ∈ T, w = a * b := by
  rw [Subgroup.sup_eq_closure] at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 1, T.one_mem, by simp⟩
    · exact ⟨1, A.one_mem, x, hx, by simp⟩
  | one => exact ⟨1, A.one_mem, 1, T.one_mem, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a * (b * a' * b⁻¹), A.mul_mem ha (hTn b hb a' ha'), b * b', T.mul_mem hb hb', by group⟩
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b⁻¹ * a⁻¹ * b⁻¹⁻¹, hTn _ (T.inv_mem hb) _ (A.inv_mem ha), b⁻¹, T.inv_mem hb, by group⟩

theorem comm_central {g g' z z' : G} (hz : z ∈ Subgroup.center G) (hz' : z' ∈ Subgroup.center G) :
    ⁅g * z, g' * z'⁆ = ⁅g, g'⁆ := by
  have c : ∀ w, z * w = w * z := fun w => (Subgroup.mem_center_iff.1 hz w).symm
  have c' : ∀ w, z' * w = w * z' := fun w => (Subgroup.mem_center_iff.1 hz' w).symm
  have e1 : g * z * (g' * z') = g * g' * (z * z') := by
    rw [mul_assoc g z, ← mul_assoc z g', c g']; group
  have e2 : g' * z' * (g * z) = g' * g * (z * z') := by
    rw [mul_assoc g' z', ← mul_assoc z' g, c' g, mul_assoc g z', c' z, c z']; group
  have e3 : ∀ a b : G, ⁅a, b⁆ = a * b * (b * a)⁻¹ := fun a b => by
    rw [commutatorElement_def]; group
  rw [e3, e3, e1, e2]; group

theorem perfect_le {Γ Γg T Y : Subgroup G} (hgΓ : Γg ≤ Γ) (hn : ∀ g ∈ Γ, ∀ h ∈ Γg, g * h * g⁻¹ ∈ Γg)
    (hT : T ≤ Γ) (hs : Group.IsSolvable T) (hΓ : Γ ≤ Γg ⊔ T) (hY : ⁅Y, Y⁆ = Y)
    (hYZ : Y ≤ Γ ⊔ Subgroup.center G) : Y ≤ Γg := by
  have hYΓ : Y ≤ Γ := by
    rw [← hY, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨g, hg, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hYZ ha)
    obtain ⟨g', hg', z', hz', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hYZ hb)
    rw [comm_central hz hz', commutatorElement_def]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg hg') (Γ.inv_mem hg)) (Γ.inv_mem hg')
  let N : Subgroup Γ := Γg.subgroupOf Γ
  have hNn : N.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact hn g g.2 a ha⟩
  let π : Γ →* Γ ⧸ N := QuotientGroup.mk' N
  let f : T →* Γ ⧸ N := π.comp (Subgroup.inclusion hT)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨a, ha, b, hb, e⟩ := mem_mul_of_sup
      (fun b hb a ha => hn b (hT hb) a ha) (hΓ γ.2)
    refine ⟨⟨b, hb⟩, ?_⟩
    have haΓ : a ∈ Γ := hgΓ ha
    have e' : γ = ⟨a, haΓ⟩ * Subgroup.inclusion hT ⟨b, hb⟩ := Subtype.ext e
    have h1 : π ⟨a, haΓ⟩ = 1 := by
      show ((⟨a, haΓ⟩ : Γ) : Γ ⧸ N) = 1
      rw [QuotientGroup.eq_one_iff]; exact ha
    show π _ = π γ
    rw [e', map_mul, h1, one_mul]
  have : Group.IsSolvable (Γ ⧸ N) := Group.isSolvable_of_surjective hf
  let Y' : Subgroup Γ := Y.subgroupOf Γ
  have hmap : Y'.map Γ.subtype = Y := by
    rw [Subgroup.subgroupOf_map_subtype]; exact inf_eq_left.2 hYΓ
  have hY' : ⁅Y', Y'⁆ = Y' := by
    apply Subgroup.map_injective Γ.subtype_injective
    rw [Subgroup.map_commutator, hmap, hY]
  let P : Subgroup (Γ ⧸ N) := Y'.map π
  have hP : ⁅P, P⁆ = P := by
    show ⁅Y'.map π, Y'.map π⁆ = Y'.map π
    rw [← Subgroup.map_commutator, hY']
  have hd : ∀ d, P ≤ derivedSeries (Γ ⧸ N) d := by
    intro d
    induction d with
    | zero => exact le_top
    | succ d ih =>
      rw [derivedSeries_succ, ← hP]
      exact (hP.symm ▸ Subgroup.commutator_mono ih ih)
  obtain ⟨d, hd0⟩ := Group.IsSolvable.solvable (G := Γ ⧸ N)
  intro y hy
  have h1 : π ⟨y, hYΓ hy⟩ ∈ P := ⟨⟨y, hYΓ hy⟩, hy, rfl⟩
  have h2 := hd d h1
  rw [hd0, Subgroup.mem_bot] at h2
  have h3 : (⟨y, hYΓ hy⟩ : Γ) ∈ N := (QuotientGroup.eq_one_iff _).1 h2
  exact h3
end grp

end DworkFamily.M.PerfectSubgroupSoluble
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.M.PerfectSubgroupSoluble

variable {n : ℕ} {k : Type} [Field k]

theorem col_ne (Y : GL (Fin n) k) (j : Fin n) : ∃ i, Y.val i j ≠ 0 := by
  by_contra h
  push Not at h
  have e : (Y⁻¹ * Y).val j j = 1 := by simp
  rw [Units.val_mul, Matrix.mul_apply] at e
  simp [h] at e

theorem inv_diag (x : GL (Fin n) k) (l : Fin n → k) (hl : ∀ j, l j ≠ 0)
    (hx : x.val = Matrix.diagonal l) : (x⁻¹).val = Matrix.diagonal (fun j => (l j)⁻¹) := by
  have h1 : x.val * Matrix.diagonal (fun j => (l j)⁻¹) = 1 := by
    rw [hx, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j; exact mul_inv_cancel₀ (hl j)
  calc (x⁻¹).val = (x⁻¹).val * (x.val * Matrix.diagonal (fun j => (l j)⁻¹)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, ← Units.val_mul]; simp

end DworkFamily.M.PerfectSubgroupSoluble
end
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.F.DiagonalTraceField
open DworkFamily.M.PerfectSubgroupSoluble

variable {n : ℕ} {k : Type} [Field k]

theorem eig (F' : GL (Fin n) k →* GL (Fin n) k) (X x z y : GL (Fin n) k) (l m : Fin n → k) (w : k)
    (hx : x.val = Matrix.diagonal l) (hFx : (F' x).val = Matrix.diagonal m) (hyF : F' y = y)
    (e : y * z = X * x * X⁻¹) (hcv : (z⁻¹ * F' z).val = Matrix.diagonal (fun _ => w)) :
    ∀ j, ∃ i, l i * w = m j := by
  set c : GL (Fin n) k := z⁻¹ * F' z with hc
  have hcc : c ∈ Subgroup.center (GL (Fin n) k) :=
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨w, by rw [hcv]; rfl⟩
  have e2 : y * F' z = F' X * F' x * (F' X)⁻¹ := by
    have := congrArg F' e
    rwa [map_mul, map_mul, map_mul, map_inv, hyF] at this
  have hyz : y = X * x * X⁻¹ * z⁻¹ := by rw [← e]; group
  have e3 : X * x * X⁻¹ * c = F' X * F' x * (F' X)⁻¹ := by
    rw [← e2, hyz, hc]; group
  set Y : GL (Fin n) k := X⁻¹ * F' X with hY
  have cX : c * X = X * c := (Subgroup.mem_center_iff.1 hcc X).symm ▸ rfl
  have e4 : x * c * Y = Y * F' x := by
    have : X * (x * c * Y) = X * (Y * F' x) := by
      calc X * (x * c * Y) = (X * x * X⁻¹ * (X * c)) * (X⁻¹ * F' X) := by rw [hY]; group
        _ = (X * x * X⁻¹ * c) * X * (X⁻¹ * F' X) := by rw [← cX]; group
        _ = F' X * F' x * (F' X)⁻¹ * F' X := by rw [e3]; group
        _ = X * (Y * F' x) := by rw [hY]; group
    exact mul_left_cancel this
  have e5 : x.val * Matrix.diagonal (fun _ => w) * Y.val = Y.val * Matrix.diagonal m := by
    have h6 : (x * c * Y).val = (Y * F' x).val := by rw [e4]
    have h7 : (x * c * Y).val = x.val * c.val * Y.val := rfl
    have h8 : (Y * F' x).val = Y.val * (F' x).val := rfl
    rw [h7, h8, hcv, hFx] at h6
    exact h6
  intro j
  obtain ⟨i, hi⟩ := col_ne Y j
  refine ⟨i, ?_⟩
  have h := congrFun (congrFun e5 i) j
  rw [hx, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  exact mul_right_cancel₀ hi (by rw [h]; ring)

theorem dmap {Q : ℕ} (hQ : Q ≠ 0) (v : Fin n → k) :
    (Matrix.diagonal v).map (fun a : k => a ^ Q) = Matrix.diagonal (fun j => v j ^ Q) := by
  ext i j
  by_cases e : i = j
  · subst e; simp
  · simp [Matrix.diagonal_apply_ne _ e, hQ]

end DworkFamily.F.DiagonalTraceField
end
end
