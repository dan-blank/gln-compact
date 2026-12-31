import GaussianModel.FormsAsCovers.Bounds.FieldMixtures.PieceLimit
import GaussianModel.FormsAsCovers.HallTheorem.Gluing.MarriageTheorem
import GaussianModel.AllRanks.Variety.StructureModule
import GaussianModel.AllRanks.Variety.CommonDenominators
import GaussianModel.FormsAsCovers.HallTheorem.ThickModules.ClearedDenominators

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety Hall Filter Topology
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)
open QuaternionForms (NRing)
open Glue (own rank_act_self)

attribute [local instance] Abelian.hasFiniteBiproducts

universe u₁ v₁

variable {K R 𝔄 E V : Type} [OpField K] [OpField R] [NRing 𝔄] [AddCommGroup E] [Module ℚ E] {C : Type u₁} [Category.{v₁} C] [Abelian C] [SemiLength C] {X : C}
  (W : Words K 𝔄) (ρ : 𝔄 →+* End X) (𝒰 : Ultrafilter (𝔄 × 𝔄)) (T : 𝔄 →+* R)

structure IsField : Prop extends IsEigen ρ 𝒰 where
  smul (g : GaussianFoundations.Laurent.Sym) (x) : T (g • x) = g • T x
  norm (x) : ‖T x‖ = share ρ 𝒰 (ρ x)

variable {ρ 𝒰 T} {Y : Pads K E} {S : Set Site} {deg : V → Val E → ℝ} {u v w : V} {δ ε : ℝ}

namespace IsField

variable (h : IsField ρ 𝒰 T)
include h

theorem lies {x} (o : Lies S x) : Lies S (T x) := o.of fun g e => by rw [← h.smul, e]

def const : K →ₒ R := ⟨T.comp W.const, fun g a => by simp [W.const_smul, h.smul], norm_act _⟩

variable {W} (M : Letter Y W S deg)

@[simps] def secMod : SecMod Y (h.const W) S deg where
  countable := M.countable
  subset := M.subset
  act v w s := T (M.act v w s)
  act_add a b := by rw [M.act_add a b, map_add]
  act_mul a b := by rw [← map_mul, M.act_mul a b]
  act_cst v a := by rw [M.act_cst, map_mul]; exact congrArg _ (show h.const W (ev a) = _ by simp)
  lies a o := h.lies (M.lies a o)

variable {M}

end IsField

variable {D : Type*} [Category D] [Abelian D] [SemiLength D] [Linear ℤ D] (J : RamanujanBound.LenFunctor ℤ C D 1)

theorem rank_cokernel_map (f : X ⟶ X) {b : X ⟶ X} {b'} (e : b' = J.map b) : rank (J.map f ≫ cokernel.π b') = rank (f ≫ cokernel.π b) := by
  subst e
  have := RamanujanBound.rank_comp_mono (J.map f ≫ J.map (cokernel.π b)) (PreservesCokernel.iso J.toFunctor b).hom
  rwa [Category.assoc, PreservesCokernel.π_iso_hom, ← Functor.map_comp, RamanujanBound.rank_map, one_mul] at this

theorem share_map (w : End X) : share (mapAction ρ J.toFunctor) 𝒰 (mapAction (.id (End X)) J.toFunctor w) = share ρ 𝒰 w := by
  have e : (mapAction (.id (End X)) J.toFunctor w).asHom = J.map w.asHom := rfl
  have k (p) : mean (mapAction ρ J.toFunctor) p (mapAction (.id (End X)) J.toFunctor w) = mean ρ p w := by
    unfold mean piece
    have b := act_mapAction ρ J.toFunctor p.2
    rw [e, act_mapAction ρ _ p.1, ← Functor.map_comp_assoc, rank_cokernel_map J _ b, rank_cokernel_map J _ b, Category.assoc]
  simp only [share, k]

theorem mixed_map {ι : Type} (ω : ι → End X) (g f) :
    mixed (mapAction ρ J.toFunctor) (fun i => mapAction (.id _) J.toFunctor (ω i)) g f = mapAction (.id _) J.toFunctor (mixed ρ ω g f) := by
  rw [← RingHom.comp_apply]; congr 1
  exact FreeRing.hom_ext (by rintro (a | i) <;> simp only [RingHom.comp_apply, mixed_word, mixed_wild]; rfl)

theorem share_onto {o φ : End X} (h : size o ≤ size (o * φ)) : share ρ 𝒰 o ≤ share ρ 𝒰 (o * φ) :=
  le_of_tendsto_of_tendsto' (tendsto_mean ..) (tendsto_mean ..) fun p => div_le_div_of_nonneg_right (by
    have := RamanujanBound.rank_frobenius φ.asHom o.asHom (piece ρ p)
    change rank o.asHom ≤ rank (φ.asHom ≫ o.asHom) at h
    change _ ≤ rank ((φ.asHom ≫ o.asHom) ≫ _)
    rw [Category.assoc]; linarith) (RamanujanBound.rank_nonneg _)

end FormsAsCovers.Bound.Field
