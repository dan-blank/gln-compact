import AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeStatements
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.RationalLattice
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Barycentres
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.AtPrimes
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.InducedLattices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Gr FiniteLengthSystem PP Tower Tower.Sight WF
namespace Ov

section
variable {L : Type u} {L' : Type v} [RkLat L] [RkLat L']
theorem mass_eq_of_valuedMap (e : LengthPreservingMonotoneMap L L') : mass L' = mass L := (congrArg val e.ht.symm).trans (e.hv ⊤)
theorem valuedMap_bot (e : LengthPreservingMonotoneMap L L') : e.f ⊥ = ⊥ := RkLat.eq_bot_of_val (by rw [e.hv, RkLat.val_bot])
theorem valuedMap_isChain (e : LengthPreservingMonotoneMap L L') {c : ℕ → L} {n} (h : Chn c n) : Chn (fun b => e.f (c b)) n :=
  ⟨fun _ _ l => e.f.monotone (h.1 l), by beta_reduce; rw [h.2.1, e.ht], by beta_reduce; rw [h.2.2, valuedMap_bot]⟩
theorem graded_join_term_map_of_scaling (f : L → L') (s : ℝ) (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hv : ∀ x, val (f x) = s * val x) (c : ℕ → L) (n x y) : jt (fun b => f (c b)) n (f x) (f y) = s * jt c n x y := by
  simp only [jt, Finset.mul_sum, ← hi, ← hs, hv, mul_sub]
variable {N : Type} [RkLat N] {K : Sublattice N}
theorem cl_join (F : LengthPreservingMonotoneMap N L) (F' : LengthPreservingMonotoneMap N L') (w w') (h : ∀ x ∈ K, val (F.f x ⊔ w) ≤ val (F'.f x ⊔ w')) {x}
    (hx : x ∈ ValLat.cl (K : Set N)) : val (F.f x ⊔ w) ≤ val (F'.f x ⊔ w') := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha, d⟩ := hx (ε / 2) (by positivity)
  have h₁ := abs_le.1 ((ValLat.abs_val_sub_le _ _).trans ((ValLat.d1_sup_le _ _ w).trans (ValLat.d1_map_le F.f.monotone F.hv x a)))
  have h₂ := abs_le.1 ((ValLat.abs_val_sub_le _ _).trans ((ValLat.d1_sup_le _ _ w').trans (ValLat.d1_map_le F'.f.monotone F'.hv x a)))
  linarith [h a ha, h₁.2, h₂.1]
theorem dist_le (hJ : JoinProperty.{u, v}) (F : LengthPreservingMonotoneMap N L) (F' : LengthPreservingMonotoneMap N L')
    (h : ∀ x ∈ K, ∀ y ∈ K, val (F.f x ⊔ F.f y) ≤ val (F'.f x ⊔ F'.f y)) {x y} (hx : x ∈ St K) (hy : y ∈ St K) :
    dist (F.fil x) (F.fil y) ≤ dist (F'.fil x) (F'.fil y) :=
  hJ _ _ _ _ ((mass_eq_of_valuedMap F).trans (mass_eq_of_valuedMap F').symm) (fun _ => (F.hv _).trans (F'.hv _).symm)
    (fun _ => (F.hv _).trans (F'.hv _).symm) fun a b => cl_join F F' _ _ (fun x hx => by
      rw [sup_comm, sup_comm (F'.f x)]
      exact cl_join F F' _ _ (fun y hy => h y hy x hx) (hy b)) (hx a)
end

theorem gradedDist_eq_dist_of_join (hJ : JoinProperty.{0, 0}) {L : Type} [RkLat L] {c : ℕ → L} {n} (g : Grd c n) (x y) :
    dG c n x y = dist (g.e.fil x) (g.e.fil y) := by
  have k : ∀ g g' : Grd c n, dist (g.e.fil x) (g.e.fil y) ≤ dist (g'.e.fil x) (g'.e.fil y) := fun g g' =>
    hJ _ _ _ _ ((mass_eq_of_valuedMap g.e).trans (mass_eq_of_valuedMap g'.e).symm) (fun _ => (g.e.hv _).trans (g'.e.hv _).symm)
      (fun _ => (g.e.hv _).trans (g'.e.hv _).symm) fun a b => ((g.joint _ _).trans (g'.joint _ _).symm).le
  rw [dG, dif_pos ⟨g⟩]
  exact le_antisymm (k _ _) (k _ _)
section
variable {L P : Type} [RkLat L] [Fintype P] [Nonempty P]
theorem gradedJoinVal_uniformFamily (c : ℕ → L) (n) (x y : FamT (weightAux P) P L) :
    jt (L := FamT (weightAux P) P L) (fun b _ => c b) n x y = (weightAux P).1 * ∑ p, jt c n (x p) (y p) := by
  simp only [jt]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => FamT.val_sub _ _
theorem gradedDist_uniformFamily (hG : GrdLaws) (hJ : JoinProperty.{0, 0}) {c : ℕ → L} {n} (h : Chn c n) (x y : P → Fil L) :
    dG (L := FamT (weightAux P) P L) (fun b _ => c b) n (FamT.toFil _ x) (FamT.toFil _ y) ^ 2 =
      (weightAux P).1 * ∑ p, dG c n (x p) (y p) ^ 2 := by
  obtain ⟨g⟩ := hG.ex c n h
  let g' : Grd (L := FamT (weightAux P) P L) (fun b _ => c b) n :=
    { G := FamT (weightAux P) P g.G
      e := famV (P := fun _ => P) (T := fun _ => L) (T' := fun _ => g.G) (fun _ _ => g.e) 0
      joint := fun x y => by
        rw [gradedJoinVal_uniformFamily, FamT.val_def]
        exact congrArg _ (Finset.sum_congr rfl fun p _ => g.joint _ _) }
  simp only [gradedDist_eq_dist_of_join hJ g]
  rw [gradedDist_eq_dist_of_join hJ g', ← FamT.dist_toFil]
  rfl
end

section
variable {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N)
theorem exists_gradedDist_ultralimit (hG : GrdLaws) (hJ : JoinProperty.{0, 0}) (c : ∀ j, ℕ → T j) (n : ℕ → ℕ) (h : ∀ j, Chn (c j) (n j)) :
    ∃ (G : Type) (_ : RkLat G) (g : LengthPreservingMonotoneMap N G),
    (∀ x y, Tendsto (fun j => jt (c j) (n j) (x j) (y j)) 𝒰 (𝓝 (val (g.f (U.cls x) ⊔ g.f (U.cls y))))) ∧
    ∀ x y, Fil.UniformlySquareIntegrable 𝒰 x → Fil.UniformlySquareIntegrable 𝒰 y →
      Tendsto (fun j => dG (c j) (n j) (x j) (y j)) 𝒰 (𝓝 (dist (g.fil (U.lim x)) (g.fil (U.lim y)))) := by
  have g := fun j => (hG.ex _ _ (h j)).some
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨G, _, ⟨U'⟩⟩ := RkLat.exists_ultra' 𝒰 (fun j => (g j).G) C (hC.mono fun j a => (mass_eq_of_valuedMap (g j).e).trans_le a)
  refine ⟨G, _, um U U' fun j => (g j).e, fun x y => ?_, fun x y a b => ?_⟩
  · rw [ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
    exact (U'.tendsto_val _).congr fun j => (g j).joint _ _
  · obtain ⟨a₁, a₂⟩ := ultraproductMap_lim U U' (fun j => (g j).e) a
    obtain ⟨b₁, b₂⟩ := ultraproductMap_lim U U' (fun j => (g j).e) b
    rw [a₂, b₂]
    exact (U'.tendsto_dist a₁ b₁).congr fun j => (gradedDist_eq_dist_of_join hJ _ _ _).symm
end

section
variable {A : Arith} {G σ μ : Type} [Group G] [Fintype G] [Fintype σ] [Fintype μ] {π : G →* GG Name}
variable [Nonempty σ] [Nonempty μ]
def piV (A : Arith) (σ μ : Type) [Fintype σ] [Fintype μ] [Nonempty σ] [Nonempty μ] :
    LengthPreservingMonotoneMap (FamT (weightAux μ) μ (Tm A.toLeveledPartitionPartyModel σ)) (Tm A.toLeveledPartitionPartyModel (σ × μ)) where
  f := ⟨fun x _ => Sub.pi fun q => x q (), fun _ _ h _ => Sub.pi_mono fun q => h q ()⟩
  hv x := by
    rw [val_eq_inv_card_mul_length, FamT.val_def]
    change _ * lg (Sub.pi fun q => x q () : A.M.Sub (σ × μ)) = _
    simp only [length_pi₂, val_eq_inv_card_mul_length, weightAux, ← Finset.mul_sum, card_prod]
    push_cast; ring
  ht := funext fun _ => Sub.pi_top
def emb (A : Arith) (σ μ : Type) [Fintype σ] [Fintype μ] [Nonempty σ] [Nonempty μ] :
    LengthPreservingMonotoneMap (Tm A.toLeveledPartitionPartyModel σ) (Tm A.toLeveledPartitionPartyModel (σ × μ)) :=
  (piV A σ μ).comp (diag (fun _ => μ) (fun _ => Tm A.toLeveledPartitionPartyModel σ) 0)
end

end Ov
end PeriodBoundGradedLattices
