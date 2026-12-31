import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Local
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.GammaFactor
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z PadicHodge Rec
open Mix (IsWtUnit)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {G : Subgroup GQ} {g : GQ} (L : Leg p)

section
open Classical
def om (P : Prop) : Rec.Char p L.𝒢 := if P then L.A.eps else 1
def sg (P : Prop) : L.𝒢 →ₜ* L.𝒢 := if P then .inv _ else .id _
def tw (P : Prop) (ψ : Rec.Char p L.𝒢) : Rec.Char p L.𝒢 := om L P * ψ.comp (sg L P)
def kk (P : Prop) (l : Emb p L.K → ℤ) : Emb p L.K → ℤ := if P then 1 - l else l
end

theorem tw_pos {P} (h : P) : tw L P = (L.A.eps / ·) := funext fun ψ => by
  rw [tw, om, sg, if_pos h, if_pos h, div_eq_mul_inv]; exact congrArg _ (DFunLike.ext _ _ (map_inv ψ))
theorem tw_neg {P} (h : ¬ P) : tw L P = id := funext fun ψ => by rw [tw, om, sg, if_neg h, if_neg h]; exact one_mul ψ

theorem char_toC_div (χ ψ : Rec.Char p L.𝒢) (a) : Rec.Char.toC (χ / ψ) a = χ.toC a / ψ.toC a :=
  (congrArg (algebraMap (Qp p) ℂ_[p]) (Units.val_div_eq_div_val (χ a) (ψ a))).trans (map_div₀ ..)

theorem on_eq (ψ : Rec.Char p L.𝒢) {a : L.K} (h : a ≠ 0) : ψ.on L.A.art a = ψ.toC (L.A.art (.mk0 a h)) := by
  simp [Rec.Char.on, h]

variable (B g) in
def localWeights₂ (k : GQ → ℤ) (τ : Emb p L.K) : ℤ := k (g * B.loc g (Function.invFun (Rec.emb L.K) τ))

variable (B g) in
structure Has (ψ : Rec.Char p L.𝒢) (k : GQ → ℤ) : Prop where
  wt : HasIntegerWeights (ψ.on L.A.art) (localWeights₂ B g L k)
  eq : ∀ s, localWeights₂ B g L k (Rec.emb L.K s) = k (g * B.loc g s)
  ne : k 1 + k Qb.conj ≠ 0 → ∃ a ≠ 0, smooth (ψ.on L.A.art) (localWeights₂ B g L k) a ≠ 1

variable {L} (hL : L.IsAt t star G g) {ψ : Rec.Char p L.𝒢} {k : GQ → ℤ}
include hL

theorem Has.crit (h : Has B g L ψ k) (c : t.Crit k) : L.Crit (tw L (B.inducedPlace g ∈ B.P star) ψ) (kk L (B.inducedPlace g ∈ B.P star) (localWeights₂ B g L k)) := by
  refine ⟨?_, (Rec.emb_surjective L.K).forall.2 fun s => ?_⟩ <;> rw [kk] <;> split_ifs with hP
  · rw [tw_pos L hP]
    filter_upwards [h.wt, L.A.hasIntegerWeights_eps, eventually_ne_nhds one_ne_zero] with a x y n
    rw [on_eq L _ n] at x y ⊢
    rw [char_toC_div, x, y, algChar, algChar, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun τ _ => (zpow_sub₀ ((map_ne_zero τ).2 n) _ _).symm
  · rw [tw_neg L hP]; exact h.wt
  · rw [hL.type, ← c, Pi.sub_apply, h.eq]; simp [hP]; omega
  · rw [hL.type, ← c, h.eq]; simp [hP]

omit hL in
theorem prod_steps {ι : Type} [Fintype ι] {v : ι → QPlace} (hv : ∀ i, (v i).char = p) (inj : ∀ i j, v j ∈ primeOf G (v i) → i = j) {I₀ S}
    (h₀ : IsFinitePlaceSet G I₀) (le : I₀ ⊆ S) (hS : IsLev p G S) {V : Set QPlace → ℂ_[p]} {x y : ι → ℂ_[p]}
    (h : ∀ i I, IsFinitePlaceSet G I → I ⊆ S → (v i ∈ I ↔ v i ∈ I₀) → x i * V I = y i * V (I ∪ primeOf G (v i))) :
    (∏ i, x i) * V I₀ = (∏ i, y i) * V (I₀ ∪ ⋃ i, primeOf G (v i)) := by
  classical
  suffices ∀ s : Finset ι, (∏ i ∈ s, x i) * V I₀ = (∏ i ∈ s, y i) * V (I₀ ∪ ⋃ i ∈ s, primeOf G (v i)) by simpa using this .univ
  refine Finset.induction (by simp) fun i s n ih => ?_
  have sub : I₀ ∪ ⋃ i ∈ s, primeOf G (v i) ⊆ S := Set.union_subset le (Set.iUnion₂_subset fun j _ _ ⟨a, ha, e⟩ => e ▸ hS.stable a ha _ (hS.above _ (hv j)))
  rw [Finset.prod_insert n, Finset.prod_insert n, mul_assoc, ih, mul_left_comm, h i (I₀ ∪ ⋃ i ∈ s, primeOf G (v i)) ⟨fun a ha w => Or.imp (h₀.stable a ha w) fun k => ?_,
    hS.finite.subset (Set.image_mono sub)⟩ sub (or_iff_left fun k => ?_), Finset.set_biUnion_insert, Set.union_assoc, Set.union_comm (primeOf G (v i))]
  · ring
  · obtain ⟨j, hj, b, hb, rfl⟩ := Set.mem_iUnion₂.1 k
    exact Set.mem_iUnion₂.2 ⟨j, hj, _, mul_mem ha hb, mul_smul ..⟩
  · obtain ⟨j, hj, e⟩ := Set.mem_iUnion₂.1 k
    exact n (inj j i e ▸ hj)

end ArtinSoluble.C.Zeta.Flip.Join
