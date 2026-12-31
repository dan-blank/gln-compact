import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Circle
import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.CocycleLineBundles
namespace ArtinAllFields.ComplexKTheory
open Matrix KTheoryExactness
open scoped Kronecker

section Ring
variable {R S T ι κ : Type} [CommRing R] [CommRing S] [CommRing T] [Fintype ι] [Fintype κ] {e : Matrix ι ι R} {f : Matrix κ κ R}

theorem map_cls (u : R →+* S) (he : e * e = e) : K0.map u (cls e he) = cls (e.map u) (by rw [← Matrix.map_mul, he]) :=
  map_toK u (IdempotentMatrix.mk e he).v
theorem cls_eq (he hf) (a : Matrix ι κ R) (b : Matrix κ ι R) (h : a * b = e) (h' : b * a = f) : cls e he = cls f hf :=
  congrArg toK ((v_eq (P := ⟨e, he⟩) (Q := ⟨f, hf⟩)).2 ⟨a, b, h, h'⟩)
theorem cls_fromBlocks (he hf h) : cls (fromBlocks e 0 0 f) h = cls e he + cls f hf := toK.map_add (IdempotentMatrix.mk e he).v (IdempotentMatrix.mk f hf).v
theorem cls_kronecker (he hf h) : cls (e ⊗ₖ f) h = cls e he * cls f hf := toK.map_mul (IdempotentMatrix.mk e he).v (IdempotentMatrix.mk f hf).v
theorem cls_one [DecidableEq ι] : cls (1 : Matrix ι ι R) (mul_one 1) = Fintype.card ι :=
  (congrArg toK (v_free (R := R) ι)).trans (_root_.map_natCast _ _)
theorem exists_cls (x : K0 R) : ∃ (P : Idem R) (m : ℕ), x = cls P.e P.idem - m := by
  obtain ⟨a, m, h⟩ := exists_eq_toK_sub_natCast x
  obtain ⟨P, rfl⟩ := of_surj a
  exact ⟨P, m, h⟩

theorem stable_of_cls_eq (he hf) (h : cls e he = cls f hf) : ∃ (m : ℕ) (a : Matrix (ι ⊕ Fin m) (κ ⊕ Fin m) R)
    (b : Matrix (κ ⊕ Fin m) (ι ⊕ Fin m) R), a * b = fromBlocks e 0 0 1 ∧ b * a = fromBlocks f 0 0 1 := by
  obtain ⟨m, hm⟩ := stable (a := (IdempotentMatrix.mk e he).v) (b := (IdempotentMatrix.mk f hf).v) h
  rw [← v_fin, ← v_add, ← v_add, v_eq] at hm
  exact ⟨m, hm⟩
end Ring

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[simp] theorem pull_id (x : K X) : pull (.id X) x = x := K0_map_id x
theorem pull_pull (f : C(X, Y)) (g : C(Y, Z)) (x : K Z) : pull f (pull g x) = pull (g.comp f) x := pull_pull' f g x
theorem point [Unique X] : Function.Bijective (Int.cast : ℤ → K X) := point'
section Line
variable {Γ : Type} [Group Γ] (c : Cocycle Γ X)
theorem Cocycle.line_one : c.line 1 = 1 := line_one' c
theorem Cocycle.line_mul (χ ψ : Γ →* ℂ) : c.line (χ * ψ) = c.line χ * c.line ψ := line_mul' c χ ψ
end Line

variable [CompactSpace X]

theorem pull_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : pull f = pull g :=
  let ⟨F⟩ := h; pull_path F.toContinuousMap F.apply_zero F.apply_one

variable [T2Space X]

theorem prod_eq_zero {ι : Type} [Fintype ι] (A : ι → Set X) (hA : ∀ i, IsClosed (A i)) (hX : ∀ x, ∃ i, x ∈ A i) (ξ : ι → K X)
    (h : ∀ i, pull (⟨Subtype.val, continuous_subtype_val⟩ : C(A i, X)) (ξ i) = 0) : ∏ i, ξ i = 0 :=
  (pull_id _).symm.trans (prod_eq_zero' A hA ξ h .univ (.id X) (by simpa using hX))

end ArtinAllFields.ComplexKTheory
