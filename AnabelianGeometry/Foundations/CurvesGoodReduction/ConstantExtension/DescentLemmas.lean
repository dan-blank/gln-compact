import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace V

open B

section DescA

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem valuation_uniformizer_pos₇ {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.mpr (Voc_unif_ne_zero V ht)

theorem CPDesc_zpow_le {V : HPlace k F} {t : F} (ht : IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos₇ ht) ht.1

theorem CPDesc_zpow_inj {V : HPlace k F} {t : F} (ht : IsUnif V t) {m n : ℤ}
    (h : V.1.valuation t ^ m = V.1.valuation t ^ n) : m = n :=
  zpow_right_injective₀ (valuation_uniformizer_pos₇ ht) (ne_of_lt ht.1) h

theorem CPDesc_div_unique (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} {D E : HDiv k F}
    (hD : IsDivOf k F f D) (hE : IsDivOf k F f E) : D = E := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact CPDesc_zpow_inj ht ((hD V t ht).symm.trans (hE V t ht))

theorem CPDesc_div_mul {f g : F} {D E : HDiv k F} (hD : IsDivOf k F f D)
    (hE : IsDivOf k F g E) : IsDivOf k F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem CPDesc_div_inv {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) :
    IsDivOf k F f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

theorem CPDesc_val_const (V : HPlace k F) (c : k) (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.1.valuation (algebraMap k F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hne)).mp h2)

theorem CPDesc_div_const (c : k) (hc : c ≠ 0) : IsDivOf k F (algebraMap k F c) 0 := by
  intro V t ht
  rw [Finsupp.zero_apply, zpow_zero]
  exact CPDesc_val_const V c hc

theorem CPDesc_div_one : IsDivOf k F (1 : F) 0 := by
  have h := CPDesc_div_const (F := F) (1 : k) one_ne_zero
  rwa [map_one] at h

theorem inL_of_isDivOf_of_neg_le₄ {f : F} {D E : HDiv k F} (hE : IsDivOf k F f E)
    (h : ∀ V, -(D V) ≤ E V) : InL D f := by
  intro V t ht
  rw [hE V t ht, CPDesc_zpow_le ht]
  exact h V

theorem exists_eq_const_of_isDivOf_zero (hL : Module.finrank k (LSp (0 : HDiv k F)) = 1) {f : F}
    (hf : IsDivOf k F f 0) : ∃ c : k, f = algebraMap k F c := by
  have hmem : f ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (inL_of_isDivOf_of_neg_le₄ hf (fun V => by simp))
  have h1mem : (1 : F) ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (inL_of_isDivOf_of_neg_le₄ CPDesc_div_one (fun V => by simp))
  have hnz : (⟨1, h1mem⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).mp hL ⟨f, hmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul, Algebra.smul_def, mul_one] at this
  exact this.symm

theorem functionFieldAut_ext₂ {s r : ConstantPreservingAut₃ k F} (h : s.σ = r.σ) : s = r := by
  cases s; cases r; cases h; rfl

def CPDesc_comp (x y : ConstantPreservingAut₃ k F) : ConstantPreservingAut₃ k F :=
  ⟨y.σ.trans x.σ, fun c => by
      obtain ⟨c1, h1⟩ := y.keep c
      obtain ⟨c2, h2⟩ := x.keep c1
      exact ⟨c2, by simp only [RingEquiv.trans_apply, h1, h2]⟩,
    fun c => by
      obtain ⟨c1, h1⟩ := x.keep_symm c
      obtain ⟨c2, h2⟩ := y.keep_symm c1
      exact ⟨c2, by rw [RingEquiv.symm_trans_apply, h1, h2]⟩⟩

theorem CPDesc_comp_apply (x y : ConstantPreservingAut₃ k F) (f : F) :
    (CPDesc_comp x y).σ f = x.σ (y.σ f) := rfl

def CPDesc_id : ConstantPreservingAut₃ k F := ⟨RingEquiv.refl F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

theorem CPDesc_push_id (V : HPlace k F) : HPlace.push (CPDesc_id (k := k) (F := F)) V = V := by
  apply Subtype.ext
  ext f
  simp [HPlace.push, CPDesc_id, ValuationSubring.mem_comap]

end DescA

section DescC

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem CPDesc_deg_single (Q : HPlace k F) (n : ℤ) (hQ : Q.deg = 1) :
    HDiv.deg (Finsupp.single Q n) = n := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hQ]
  simp

end DescC

end V
end PadicSections
