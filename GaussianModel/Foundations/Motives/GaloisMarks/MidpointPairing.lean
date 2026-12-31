import GaussianModel.Foundations.Motives.GaloisMarks.ValueBounds

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] {I : Type*} {N X Y : L.Sub Unit} {S : Set Site}

theorem inf_sup_indep (x : Indep X N) (y : Indep Y N) : X ⊓ Y ⊔ N = (X ⊔ N) ⊓ (Y ⊔ N) := by simpa using inf_sup_pow x y

theorem dist_sup_indep (x : Indep X N) (y : Indep Y N) : dist (X ⊔ N) (Y ⊔ N) = dist X Y * (1 - rk N) := by simpa using dist_sup_pow x y

theorem abs_rk_sub_le_of {L' : Lin} [Ranked L'] (φ : Spec L L') {x y : L'.Sub Unit} {r} (h : dist x y ≤ r) : |rk X - rk Y| ≤ dist x (φ X) + dist y (φ Y) + r := by
  rw [← φ.rk_eq X, ← φ.rk_eq Y]; linarith [abs_rk_sub_le (φ X) (φ Y), dist_triangle4 (φ X) x y (φ Y), dist_comm (φ X) x]

theorem shares_sup {x : I → L.Sub Unit} (h : ∀ i, On S (x i)) (n : On S N) (o : On Sᶜ Y) (p : rk Y < 1) (t) : shares (N ⊔ Y) x t = shares N x t := by
  have k i := (On S).sup (h i) n
  simp only [shares, ← sup_assoc]
  rw [← t.map_eval (Flag.isLat_class (On S)) k (· ⊔ Y) (fun _ _ _ _ => sup_sup_distrib_right ..)
    fun _ _ a b => inf_sup_indep (On.indep_compl a o) (On.indep_compl b o), (On.indep_compl n o).rk_sup,
    (On.indep_compl (t.eval_mem (Flag.isLat_class (On S)) k) o).rk_sup, ← mul_div_mul_right _ (1 - rk N) (sub_pos.2 p).ne']
  congr 1 <;> ring

variable [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w : ℕ} {e h H ℓ ξ P : ℝ} {ω : PrimePlace L}

namespace Setup
variable (A : Setup D G)

structure Copy where
  ϖ : Equiv.Perm Site
  fix : ∀ s ∈ A.S, ϖ s = s
  disjoint : Disjoint (A.C.sites ∪ A.S) (ϖ '' A.C.sites)

instance : Nonempty A.Copy := let ⟨ϖ, a, b⟩ := exists_copy A.countable A.C.countable (A.C.countable.union A.countable) A.disjoint.symm; ⟨ϖ, a, b⟩

variable {A} (U : A.Copy) (B : Leaves L)

namespace Copy

def K (w : ℕ) (ξ ℓ H : ℝ) (g : G) : L.Sub Unit := A.K w ξ ℓ H g ⊔ perm U.ϖ (A.StripKernel w (w ^ 5) ξ g)

@[simp] def leaves (w : ℕ) (δ h ξ : ℝ) (g : G) : Kind × ℕ → L.Sub Unit
  | (.lower, k) => perm U.ϖ (B.X k)
  | i => A.onStrips B w δ h ξ g i

def σ (w : ℕ) (δ h : ℝ) (E : Term (Kind × ℕ)) (ξ : ℝ) (g : G) : ℝ := shares (U.K w ξ (δ * (1 + δ)) (h * (1 + δ)) g) (U.leaves B w δ h ξ g) E

omit [Locals L] [Fintype G] in
theorem indep {ξ' ℓ' H' g g'} : Indep (A.K w ξ ℓ H g) (perm U.ϖ (A.K w ξ' ℓ' H' g')) := On.indep (On.inl (A.on_K ..)) (On.image (A.on_K ..) _) U.disjoint

omit [Locals L] in
theorem rk_K (k : A.BoundsData w) (f : Fits w ℓ H) (ξ g) : rk (U.K w ξ ℓ H g) = 1 - co G w ℓ H * cop G w := by
  simp [K, U.indep.rk_sup, A.rk_K _ _ f, A.rk_K _ _ (k.fits (k.pow 5))]

theorem near (k : A.BoundsData w) (f : Fits w ℓ H) (l : ((w : ℝ) ^ 25)⁻¹ ≤ ℓ) (l' : ((w : ℝ) ^ 25)⁻¹ ≤ H) (o : A.Fine ω)
    (m : log ω.1 ∈ Ico P (P + ((w : ℝ) ^ 26)⁻¹)) (g) :
    dist (redAt ω.2 (D.thick ((w : ℝ) ^ 26)⁻¹ (ξ - P - A.t) ω) (U.K w ξ ℓ H (g * A.F ω))) (redAt _ _ (U.K w (ξ - P) ℓ H g)) ≤
      8 / w * (co G w ℓ H * cop G w) := by
  have pw := k.pos
  obtain ⟨r, hr⟩ : ∃ r, ((w : ℝ) ^ 26)⁻¹ = r := ⟨_, rfl⟩
  have pr : 0 < r := by rw [← hr]; positivity
  have eq : ((w : ℝ) ^ 25)⁻¹ = w * r := by rw [← hr]; field_simp
  rw [hr] at m ⊢
  have a := thick_pos o.1 pr (ξ - P - A.t)
  have key {ℓ H} (f : Fits w ℓ H) (l : ((w : ℝ) ^ 25)⁻¹ ≤ ℓ) (l' : ((w : ℝ) ^ 25)⁻¹ ≤ H) :
      let N := A.K w (ξ + r) (ℓ - r) (H - r) (g * A.F ω)
      A.K w ξ ℓ H (g * A.F ω) ≤ N ∧ ReductionLE ω.2 (D.thick r (ξ - P - A.t) ω) (A.K w (ξ - P) ℓ H g) N ∧ (1 - 2 / w) * co G w ℓ H ≤ 1 - rk N := by
    rw [eq] at l l'
    have f' : Fits w (ℓ - r) (H - r) := by obtain ⟨⟩ := f; constructor <;> nlinarith [k.big]
    refine ⟨A.K_le _ _ f f'.thick.le (by linarith) (by linarith) (by linarith),
      o.crosses g f f'.thick.le pr (by linarith) (by linarith [m.2]) (by linarith [m.1]), ?_⟩
    rw [A.rk_K _ _ f', sub_sub_cancel]; unfold co; field_simp; nlinarith [f.pos, f.thick, mul_pos pw (mul_pos pr pr)]
  obtain ⟨x, y, z⟩ := key f l l'
  obtain ⟨x', y', z'⟩ := key (k.fits (k.pow 5)) (by grw [← pow_mul, k.pow_le 10 25]) (by rw [← pow_mul])
  have u := (redAt ω.2 (D.thick r (ξ - P - A.t) ω)).mono (sup_le_sup x ((perm U.ϖ).mono x'))
  have v := sup_le_sup (y.le o.regular a) (ReductionLE.le (R := perm U.ϖ _) (Q := perm U.ϖ _) (by simpa only [ReductionLE, Integers.locDist_perm, Emb.rk_eq] using y') o.regular a)
  rw [← redAt_sup_indep U.indep, ← redAt_sup_indep U.indep] at v
  have := f.co_pos (G := G); have : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  have : 0 ≤ 1 - 2 / (w : ℝ) := sub_nonneg.2 ((div_le_one pw).2 (by linarith [k.big]))
  refine ((dist_triangle_right ..).trans (add_le_add (dist_of_le u).le (dist_of_le v).le)).trans ?_
  simp only [Spec.rk_eq]; rw [← K, ← K, U.rk_K k f, U.rk_K k f, U.indep.rk_sup, Emb.rk_eq]
  grw [← mul_le_mul z z' (by positivity) (sub_nonneg.2 (rk_le_one _))]
  have : 0 ≤ 8 / (w : ℝ) ^ 2 * (co G w ℓ H * cop G w) := by positivity
  linear_combination this

end Copy

end Setup
end GaussianFoundations.Motives.Marks
