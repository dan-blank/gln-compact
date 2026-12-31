import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Power
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ShnirelmanIntegralSample
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Subcover
import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueSum
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]
open P.Phase hiding Rad ppow
open P.LubinTateResidues
variable [IsUltrametricDist Ω] [CompleteSpace Ω] {U : Unr p f K₀} {L : P.Cover B f κ} {C : Rec.Cover p K₀ Unit} {n : ℕ} (D : Bridge U C L n) (h : ℕ)

def idx : Rec.Pole p d ≃ P.Phase.Idx p d where
  toFun a := ⟨toEx a, a.pos⟩
  invFun a := ⟨fun i => ⟨a.1 i, by
    obtain ⟨n, m, e⟩ := (a.1 i).2
    have : (0 : ℚ) ≤ m := e ▸ mul_nonneg (a.2 i).le (by positivity)
    lift m to ℕ using mod_cast this
    exact ⟨n, m, e⟩⟩, a.2⟩

namespace Bridge

variable (d) in
def Tor : Set (d → C.X) := {y | D.x ∘ y ∈ L.torus (rd L d h)}

variable (d) in
theorem isSampleSet_torus : LT.IsSampleSet (rd L d h) ((D.x ∘ ·) '' D.Tor d h) := by
  refine ⟨rad_rd, Set.image_preimage_subset .., fun {m ω} k => ?_⟩
  choose y e using fun i => D.pts (f * h - 1) (ω i) (by
    have k := Fintype.mem_piFinset.1 k i
    have : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at k
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, this, (Polynomial.mem_nthRootsFinset this _).1 k⟩)
  have o := LT.pt_mem (L := L.toLT) (rad_rd (L := L) (h := h)) k
  have : D.x ∘ y = fun i => L.pt (rd L d h i * ω i) := funext fun i => L.c_inj ((e i).trans (o.1 i).symm)
  exact ⟨y, Set.mem_of_eq_of_mem (s := L.torus (rd L d h)) this o.2, this⟩

def up (F : (d → C.X) → ℂ_[p]) (x : d → L.X) : Ω := D.c (F (invFun D.x ∘ x))

@[simp] theorem up_x (F) (y : d → C.X) : D.up F (D.x ∘ y) = D.c (F y) := by rw [up, ← comp_assoc, invFun_comp D.inj]; rfl

def A (S : Set d) : Subring ((d → C.X) → ℂ_[p]) where
  carrier := {F | L.IsLaurentAnalyticOn (B.teich n) S ((D.x ∘ ·) '' D.Tor d h) (D.up F)}
  zero_mem' := (LT.IsLaurentAnalyticOn.const 0).congr fun _ _ => D.c.map_zero
  one_mem' := (LT.IsLaurentAnalyticOn.const 1).congr fun _ _ => D.c.map_one
  add_mem' a b := (LT.IsLaurentAnalyticOn.add a b).congr fun _ _ => D.c.map_add ..
  mul_mem' a b := (LT.IsLaurentAnalyticOn.mul (D.isSampleSet_torus d h).dom a b).congr fun _ _ => D.c.map_mul ..
  neg_mem' a := ((LT.IsLaurentAnalyticOn.const 0).sub (D.isSampleSet_torus d h).dom a).congr fun _ _ => by simp [up]

def PP (F : (d → C.X) → ℂ_[p]) : P.Phase.Idx p d → Ω := L.pp (B.teich n).tm (rd L d h) (D.up F)

def IsPrincipalPart (α : M p d) (F : (d → C.X) → ℂ_[p]) : Prop := F ∈ D.A h .univ ∧ ∀ b, D.c (α b) = D.PP h F (idx b)

variable {D h} {α : M p d} {F G g : (d → C.X) → ℂ_[p]} {S : Set d}

theorem A_close (K : ℝ) (H : ∀ δ > 0, ∃ G ∈ D.A h S, ∀ x ∈ D.Tor d h, ‖F x - G x‖ ≤ K * δ) : F ∈ D.A h S :=
  LT.IsLaurentAnalyticOn.close K fun δ k => let ⟨G, a, c⟩ := H δ k; ⟨_, a, by simpa only [Set.forall_mem_image, up_x, ← map_sub, D.norm_c]⟩

theorem principalPart_eq_shnirelman {G} (e : ∀ y ∈ D.Tor d h, D.c (F y) = G (D.x ∘ y)) (b) : D.PP h F b = L.pp (B.teich n).tm (rd L d h) G b :=
  congrFun ((D.isSampleSet_torus d h).principalPart_congr (by simpa)) b

theorem IsPrincipalPart.congr (H : D.IsPrincipalPart h α F) (e : ∀ x ∈ D.Tor d h, G x = F x) : D.IsPrincipalPart h α G :=
  ⟨A_close 0 fun _ _ => ⟨F, H.1, fun x o => by simp [e x o]⟩, fun b => (H.2 b).trans (principalPart_eq_shnirelman (fun x o => by simp [e x o]) _)⟩

theorem IsPrincipalPart.lim (J K : ℝ) (H : ∀ δ > 0, ∃ β G, D.IsPrincipalPart h β G ∧ ‖α - β‖ ≤ J * δ ∧ ∀ x ∈ D.Tor d h, ‖F x - G x‖ ≤ K * δ) : D.IsPrincipalPart h α F := by
  have an : F ∈ D.A h .univ := A_close K fun δ k => let ⟨_, G, a, _, c⟩ := H δ k; ⟨G, a.1, c⟩
  refine ⟨an, fun b => eq_of_norm_sub_le_zero (ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ : ℝ =>
    J * δ + ‖(B.teich n).tm (mon (rd L d h) (idx b).1)‖ * (K * δ)) (tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun δ k => ?_))⟩
  obtain ⟨β, G, a, u, c⟩ := H δ k
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.c (β b)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub, D.norm_c]; exact M.norm_le_iff.1 u b
  have s := D.isSampleSet_torus d h
  rw [a.2, norm_sub_rev, PP, PP, ← s.principalPart_sub an a.1]
  exact s.norm_principalPart_le₂ (LT.IsLaurentAnalyticOn.sub s.dom an a.1) (by simpa only [Set.forall_mem_image, up_x, ← map_sub, D.norm_c]) _

variable (D h)

end Bridge

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
