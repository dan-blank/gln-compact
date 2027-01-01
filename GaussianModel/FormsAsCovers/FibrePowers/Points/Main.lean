import GaussianModel.FormsAsCovers.FibrePowers.Points.IndependentCopies
import GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.RankOneSurface

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Shtuka Grand.Count
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] {ι : Type} [Finite ι]

namespace Ground
variable (G : Ground L n)

instance : Algebra ℚ (Op G.F) := Variety.algebraAlong ℚ ((OpHom.ofFEmb G.one).comp (Variety.emb (Sht.Ground L (base n)) (Op (Sht (matrices L) (base n)))))

abbrev flow : Powers.Flow G.consts := .ofScaling G.φ

def legs (i : Fin 2) : Sys G.F := letI Z := (intField L).incl (mark L); sysMap G.one (sys ⊤ (![Sht.leg₂ L (base n) Z, Sht.leg₁ L (base n) Z] i))

structure Part (𝓕 : Factor) where
  emb : SitedFieldEmbedding 𝓕.F G.F
  const {ι : Type} [Finite ι] {X : 𝓕.F.Sub ι} : 𝓕.k X → G.consts (emb X)
  flow {ι : Type} [Finite ι] (X : 𝓕.F.Sub ι) (t) : emb (𝓕.φ.emb t X) = G.φ.emb t (emb X)
  sharp : 𝓕.IsSharp
  legs : ∃ M, 𝓕.Legs M ∧ ∀ i, sysMap emb (M i) = G.legs i

variable (L n) in
theorem mark_mem [NeZero n] : legField L n ((intField L).incl (mark L)) := intField_le_legField L n ((intField L).incl_mem (mark L))

variable {G} {J : Type} {𝓕 : J → Factor} (Q : ∀ j, G.Part (𝓕 j))

def compositum : Compositum 𝓕 G.flow := ⟨(Q · |>.emb), (Q · |>.const), fun j _ _ t _ X => (Q j).flow X t⟩

variable [NeZero n] {𝓖 : Setting L n} (sees : 𝓖.SeesLegs)

def Copy.part (c : G.Copy) : G.Part 𝓖.factor := ⟨c.emb, c.mem, c.flow, 𝓖.isSharp, _, sees.legs (mark_mem L n) (mark_spec L).1 (mark_spec L).2, by
  simp only [Fin.forall_fin_two, Ground.legs, sysMap_sys, Matrix.cons_val_zero, Matrix.cons_val_one, c.legs (mark_mem L n)]; simp⟩

end Ground

variable (L n) in
theorem exists_seesLegs_one : ∃ 𝓗 : Setting L (base n), 𝓗.SeesLegs := by
  classical
  obtain ⟨⟨H, small⟩, ⟨μ⟩⟩ := And.intro (Growth.exists_isSmall L (base n)) (inferInstance : Nonempty (Mirror (matrices L) (base n)))
  obtain ⟨𝓗, sub, -⟩ := Graph.exists_setting (L := L) (n := base n) {.second H, .first μ H} Set.countable_empty
  exact ⟨𝓗, H, μ, small, sub (by simp), sub (by simp)⟩

def graphs : Base := ⟨hyperfilter ℕ, _, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩

variable (n) (F : CoverField L)

def coverField : SubField (graphs.Field L) := (rankOne L n graphs).emb.range ⊔ (CoverField.toPow (G := Kbar L) F.le_closure graphs.far).range

theorem flow_mem (t : ℝ) : coverField n F ≤ (coverField n F).preimage ((graphs.flow L).emb t) := sup_le
  ((SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_left ⟨_, trivial, (rankOne L n graphs).emb_flow X t⟩)
  ((SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_right ⟨_, trivial, CoverField.toPow_flow _ _ t X⟩)

def coverOne : SitedFieldEmbedding (Sht (matrices L) (base n)) (coverField n F).lin := (rankOne L n graphs).emb.codRestrict _ fun _ _ X => SubField.sup_left (SitedFieldEmbedding.range_self _ X)

def coverSquare : SitedFieldEmbedding F.Sq (coverField n F).lin := (CoverField.toPow (G := Kbar L) F.le_closure graphs.far).codRestrict _ fun _ _ X => SubField.sup_right (SitedFieldEmbedding.range_self _ X)

def coverFlow (t : ℝ) : SitedFieldEmbedding (coverField n F).lin (coverField n F).lin :=
  (((graphs.flow L).emb t).comp (coverField n F).incl).codRestrict _ fun _ _ X => flow_mem n F t (SubField.incl_mem _ X)

variable {n F}

theorem incl_coverOne (X : Lin.Sub _ ι) : (coverField n F).incl (coverOne n F X) = (rankOne L n graphs).emb X := SitedFieldEmbedding.incl_codRestrict ..
theorem incl_coverSquare (X : Lin.Sub _ ι) : (coverField n F).incl (coverSquare n F X) = CoverField.toPow (G := Kbar L) F.le_closure graphs.far X := SitedFieldEmbedding.incl_codRestrict ..
theorem incl_coverFlow (t) (X : Lin.Sub _ ι) : (coverField n F).incl (coverFlow n F t X) = (graphs.flow L).emb t ((coverField n F).incl X) := SitedFieldEmbedding.incl_codRestrict ..
theorem cover_ext {X Y : (coverField n F).lin.Sub ι} (e : (coverField n F).incl X = (coverField n F).incl Y) : X = Y := (coverField n F).incl.isometry.injective e

variable (n F) in
def cover : Ground L n where
  F := (coverField n F).lin
  const := (coverOne n F).comp (Sht.const _ _)
  φ.emb := coverFlow n F
  φ.emb_one X := cover_ext (by rw [incl_coverFlow, Flow.emb_one])
  φ.emb_mul p q X := cover_ext (by simp only [incl_coverFlow, Flow.emb_mul _ p q])
  φ.emb_const := by
    rintro _ _ t _ ⟨C, -, rfl⟩
    exact cover_ext (by rw [incl_coverFlow, SitedFieldEmbedding.comp_apply, incl_coverOne, ← Base.Point.emb_flow, Scaling.emb_const _ _ (SitedFieldEmbedding.range_self ..)])
  into := ⟨_, (coverField n F).incl, fun C => (incl_coverOne _).trans (Base.Point.emb_const _ C)⟩
  one := coverOne n F
  one_const _ := rfl
  one_flow X t := cover_ext (by simp only [incl_coverFlow, incl_coverOne, Base.Point.emb_flow])

theorem cover_generated : (coverOne n F).range ⊔ (coverSquare n F).range = ⊤ := top_unique fun _ _ X _ => by
  have le : coverField n F ≤ ((coverOne n F).range ⊔ (coverSquare n F).range).image (coverField n F).incl := sup_le
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, SubField.sup_left (SitedFieldEmbedding.range_self _ X), incl_coverOne X⟩)
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, SubField.sup_right (SitedFieldEmbedding.range_self _ X), incl_coverSquare X⟩)
  obtain ⟨Y, m, e⟩ := le (SubField.incl_mem _ X)
  exact cover_ext e ▸ m

variable (𝓗 : Setting L (base n)) (𝓜 : F.Moderate) (𝓣 : F.Two)

variable {𝓗} (sees : 𝓗.SeesLegs)

end FormsAsCovers.Powers.Points
