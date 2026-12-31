import ArtinConjecture.AllFields.Assembly.NullHomotopy.CayleyHamilton
import ArtinConjecture.AllFields.Assembly.ChartLinearAlgebra
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ArtinAllFields.Top
open ChartAux
variable {Λ Γ B S Δ W : Type} [CommRing Λ] [Group Γ] [CommRing B] [Algebra Λ B] [AddCommGroup S] [Module Λ S] [Module B S]
  [IsScalarTower Λ B S] [Group Δ] [Fintype Δ] [Group W] [Fintype W] {δ e : Δ →* B} {I : Ideal Λ}

theorem ChartAux.smul_congr {b c : B} (h : b - c ∈ I.map (algebraMap Λ B)) {s t : S} (hs : s - t ∈ I • (⊤ : Submodule Λ S)) :
    b • s - c • t ∈ I • (⊤ : Submodule Λ S) := by
  have : ∀ a ∈ I.map (algebraMap Λ B), ∀ s : S, a • s ∈ I • (⊤ : Submodule Λ S) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; intro s; rw [algebraMap_smul]; exact Submodule.smul_mem_smul hi trivial
    | zero => simp
    | add x y _ _ hx hy => intro s; rw [add_smul]; exact add_mem (hx s) (hy s)
    | smul a x _ hx => intro s; rw [smul_eq_mul, mul_comm, mul_smul]; exact hx _
  rw [show b • s - c • t = (b - c) • s + c • (s - t) by module]
  exact add_mem (this _ h s) (map_mem (c • LinearMap.id) hs)

omit [Fintype Δ] in
theorem ChartAux.twist_sub (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B)) (x y : Δ) : δ x * e y - δ x ∈ I.map (algebraMap Λ B) := by
  rw [← mul_sub_one]; exact Ideal.mul_mem_left _ _ (he y)

def ChartAux.tw (δ e : Δ →* B) : Δ →* B where
  toFun x := δ x * e x⁻¹
  map_one' := by simp
  map_mul' x y := by simp only [mul_inv_rev, map_mul]; ring

theorem Higman.twist (h : Higman Λ S δ) (hI : IsNilpotent I) (he : ∀ x, e x - 1 ∈ I.map (algebraMap Λ B)) :
    Higman Λ S fun x => δ x * e x⁻¹ := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : Module.End Λ S, ∀ s, u s = ∑ x, tw δ e x • ψ (tw δ e x⁻¹ • s) :=
    ⟨∑ x, tw δ e x • ψ ∘ₗ (tw δ e x⁻¹ • LinearMap.id), fun s => by simp⟩
  have hc : ∀ y s, u (tw δ e y • s) = tw δ e y • u s := fun y s => by
    rw [hu, hu, ← Equiv.sum_comp (Equiv.mulLeft y), Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_mulLeft, smul_smul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  have hb := (Module.End.isUnit_iff u).1 (isUnit_of_sub hI u fun s => by
    rw [show u s - s = u s - ∑ x, δ x • ψ (δ x⁻¹ • s) by rw [hψ], hu, ← Finset.sum_sub_distrib]
    exact sum_mem fun x _ => smul_congr (twist_sub he _ _) (map_sub_mem ψ (smul_congr (twist_sub he _ _) (by simp))))
  refine ⟨ψ ∘ₗ (LinearEquiv.ofBijective u hb).symm.toLinearMap, fun s => ?_⟩
  obtain ⟨t, rfl⟩ := hb.2 s
  change ∑ x, tw δ e x • ψ ((LinearEquiv.ofBijective u hb).symm (tw δ e x⁻¹ • u t)) = u t
  simp only [← hc, LinearEquiv.ofBijective_symm_apply_apply]
  exact (hu t).symm

end ArtinAllFields.Top
