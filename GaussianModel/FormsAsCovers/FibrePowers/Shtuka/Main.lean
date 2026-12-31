import GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Product
import GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Legs
import GaussianModel.FormsAsCovers.FibrePowers.Cover.Main
import GaussianModel.FormsAsCovers.FibrePowers.Main

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Finset
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)

variable (L : Lin) [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

def mark : (intField L).lin.Sub Unit := (intField L).toLin (exists_not_neutral L).choose

theorem mark_spec : Bdl ((intField L).incl (mark L)) ∧ ¬Neutral ((intField L).incl (mark L)) := by
  have h := (exists_not_neutral L).choose_spec
  rw [mark, SubField.incl_toLin h.1]; exact h.2

namespace Base
variable (B : Base)

def legs (i : Fin 2) : Sys (B.Field L) := letI Z := SubField.inclusion (Kbar L).int_le (mark L); sys ⊤ (![ulim _ fun i => (Kbar L).flow (B.ξ i) Z, udiag _ _ Z] i)

structure Part (𝓕 : Factor) where
  emb : SitedFieldEmbedding 𝓕.F (B.Field L)
  const {ι : Type} [Finite ι] {X : 𝓕.F.Sub ι} : 𝓕.k X → B.consts L (emb X)
  flow {ι : Type} [Finite ι] (t) (X : 𝓕.F.Sub ι) : emb (𝓕.φ.emb t X) = (B.flow L).emb t (emb X)
  sharp : 𝓕.IsSharp
  legs : ∃ M, 𝓕.Legs M ∧ ∀ i, sysMap emb (M i) = B.legs L i

variable {L B}

def Point.part (x : B.Point L n) {𝓖 : Setting L n} (h : 𝓖.SeesLegs) : B.Part L 𝓖.factor :=
  have z := intField_le_legField L n ((intField L).incl_mem (mark L))
  ⟨x.emb, x.const, fun t X => x.emb_flow X t, 𝓖.isSharp, _, h.legs z (mark_spec L).1 (mark_spec L).2, by
    have e : (intField L).incl (mark L) = (Kbar L).incl (SubField.inclusion (Kbar L).int_le (mark L)) := (SubField.incl_inclusion ..).symm
    rw [e] at z ⊢
    simp only [Fin.forall_fin_two, legs, sysMap_sys, Matrix.cons_val_zero, Matrix.cons_val_one, x.emb_leg₁ z, x.emb_leg₂ z]; simp⟩

variable (B) in
def square {F : CoverField L} (𝓜 : F.Moderate) (𝓣 : F.Two) : B.Part L (𝓜.sqFactor 𝓣) where
  emb := CoverField.toPow (G := Kbar L) F.le_closure B.far
  const := by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, (CoverField.toPow_const ..).symm⟩
  flow := CoverField.toPow_flow _ _
  sharp := 𝓜.isSharp_sq 𝓣
  legs := ⟨_, 𝓜.legs 𝓣 (Z := SubField.inclusion F.int_le (mark L)) (by simpa using (mark_spec L).1) (by simpa using (mark_spec L).2), by
    have e : SubField.inclusion (show F.field ≤ (Kbar L).field from F.le_closure) (SubField.inclusion F.int_le (mark L)) = SubField.inclusion (Kbar L).int_le (mark L) :=
      (Kbar L).incl.isometry.injective (by simp only [SubField.incl_inclusion])
    simp only [Fin.forall_fin_two, legs, sysMap_sys, Matrix.cons_val_zero, Matrix.cons_val_one, ← e]
    exact ⟨congrArg₂ _ (by simp) (CoverField.toPow_leg₂ ..), congrArg₂ _ (by simp) (CoverField.toPow_leg₁ ..)⟩⟩

variable {J : Type} {𝓕 : J → Factor} (P : ∀ j, B.Part L (𝓕 j)) {u d : ℕ} {I : Type} [Fintype I] {r : I → ℕ} [∀ i, HasField (r i)] [∀ i, NeZero (r i)]

def total : Compositum 𝓕 (B.flow L) := ⟨(P · |>.emb), (P · |>.const), fun j _ _ t _ => (P j).flow t⟩

def fibre : Compositum 𝓕 (B.baseFlow L) := ⟨(P · |>.emb), fun j _ _ _ m => B.consts_le ((P j).const m), fun j _ _ t _ => (P j).flow t⟩

structure Expected [Fintype J] (x : ∀ i, B.Point L (r i)) (d : ℕ) : Prop where
  pos : 0 < d
  independent : Independent x
  mem (i) {V} : Sht.IsTame V → ∃ j N, (𝓕 j).𝒯 N ∧ sysMap (P j).emb N = sysMap (x i).emb V
  sum : ∑ j, ((𝓕 j).d - 2 : ℝ) = d
  copies : ∑ i, (2 * frank (r i) - 2 : ℝ) = d

variable [Fintype J] [DecidableEq J] {P} {x : ∀ i, B.Point L (r i)} {R : ∀ j, (𝓕 j).Ruler}

theorem dim_eq_of_near {Ω : Lin} [Tensor Ω] [Complete Ω] [Laurent.Products Ω] {k : SubField Ω} [Volume.Exact k] {φ : Powers.Flow k} {𝓚 : Compositum 𝓕 φ}
    (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (lo : d - 1 / 2 ≤ 𝓢.D) (hi : 𝓢.D ≤ d) : 𝓢.D = d := by
  obtain ⟨m, e⟩ := 𝓚.exists_nat 𝓢
  rw [e] at lo hi ⊢
  exact hi.antisymm (Nat.cast_le.2 (Nat.le_of_lt_succ (by rify; linarith)))

namespace Expected
variable (h : Expected P x d)
include h

theorem exists_run : ∃ N : tame (P · |>.sharp), ∃ q > 1, letI X a := (total P).prod fun j => (𝓕 j).φ.run (N.1 j) q a
    Fast (B.consts L) X (((2 + d : ℕ) - 1 / 2) * q.log) ∧ Fast (B.base L) X ((d - 1 / 2) * q.log) := by
  obtain ⟨V, v, q, q1, fast⟩ := h.independent
  choose j N mem e using fun i => h.mem i (v i)
  refine ⟨⟨∏ i, Pi.mulSingle (j i) (N i), prod_mem fun i _ => (Function.forall_update_iff _ fun j => (𝓕 j).𝒯).2 ⟨mem i, fun j _ => (P j).sharp.one⟩⟩, q, q1, ?_⟩
  have eq a : (total P).prod (fun l => (𝓕 l).φ.run ((∏ i, Pi.mulSingle (M := fun j => Sys (𝓕 j).F) (j i) (N i)) l) q a) = ∏ i, sysMap (x i).emb ((Sht.scaling _ _).run (V i) q a) := by
    simp only [Scaling.run, map_prod]
    rw [Finset.prod_comm, ← prod_fn (M := fun j => Sys (𝓕 j).F), map_prod]
    refine prod_congr rfl fun l _ => ?_
    rw [← (total P).flow_prod (by positivity), map_prod, map_prod]
    exact prod_congr rfl fun i _ => by rw [((total P).prod_single ..).trans (e i), ← (V i).sys_source]; simp only [sysMap_sys, Flow.flow_sys, Scaling.flow_sys, Point.emb_flow]
  simpa only [eq, h.copies, Nat.cast_add, Nat.cast_ofNat] using fast

omit [DecidableEq J] in
theorem nonempty : Nonempty J := not_isEmpty_iff.1 fun _ => h.pos.ne' (by simpa using h.sum.symm)

theorem dim_total (𝓢 : (total P).smallness.Stable late ((total P).ruler R)) : 𝓢.D = (2 + d : ℕ) :=
  have := h.nonempty
  let ⟨N, _, q1, fast, _⟩ := h.exists_run
  dim_eq_of_near 𝓢 (le_dim_of_fast _ 𝓢 N q1 fast) ((Compositum.dim_le_total (P · |>.legs) 𝓢).trans (by rw [h.sum]; simp))

theorem hasBase {i : J} (two : (𝓕 i).d = 2) : (total P).HasBase i d :=
  Compositum.hasBase (P · |>.legs) i (by rw [sum_erase _ (by simp [two]), h.sum])

end Expected

theorem exists_independent' [Nonempty I] (𝓖 : ∀ i, Setting L (r i)) : ∃ (B : Base) (x : ∀ i, B.Point L (r i)), Independent x :=
  let ⟨B, _, h⟩ := exists_independent 𝓖 ⟨hyperfilter ℕ, _, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩; ⟨B, h⟩

theorem Independent.expected_part (h : Independent x) {𝓖 : ∀ i, Setting L (r i)} (sees : ∀ i, (𝓖 i).SeesLegs) (two : ∃ i, 2 ≤ frank (r i)) :
    Expected (fun i => (x i).part (sees i)) x (2 * ∑ i, (frank (r i) - 1)) :=
  have e : ∑ i, (2 * frank (r i) - 2 : ℝ) = (2 * ∑ i, (frank (r i) - 1) : ℕ) := by push_cast [Nat.cast_pred (fieldRank_pos _), mul_sum, mul_sub, mul_one]; rfl
  ⟨mul_pos two_pos (sum_pos' (by simp) (two.imp fun _ _ => ⟨mem_univ _, by omega⟩)), h, fun i V v => ⟨i, V, v, rfl⟩, Eq.trans (by simp) e, e⟩

variable {x : Fin u → B.Point L n} (𝓖 : Setting L n) {F : CoverField L} (𝓜 : F.Moderate) (𝓣 : F.Two)

variable (u) in
abbrev factors : Option (Fin u) → Factor := fun | none => 𝓜.sqFactor 𝓣 | some _ => 𝓖.factor

variable {𝓖} (sees : 𝓖.SeesLegs)

variable (x) in
def power : ∀ j, B.Part L (factors u 𝓖 𝓜 𝓣 j) | none => B.square 𝓜 𝓣 | some i => (x i).part sees

theorem square_mem {ι : Type} [Finite ι] (A : F.Sq.Sub ι) : B.base L ((B.square 𝓜 𝓣).emb A) :=
  CoverField.mem_of_legs (G := (B.base L).preimage (CoverField.toPow (G := Kbar L) F.le_closure B.far))
    (fun _ _ _ => (congrArg (B.base L ·) (CoverField.toPow_leg₁ ..)).mpr (B.base_leg₁ _)) (fun _ _ _ => (congrArg (B.base L ·) (CoverField.toPow_leg₂ ..)).mpr (B.base_leg₂ _)) A

end Base
end FormsAsCovers.Powers.Shtuka
