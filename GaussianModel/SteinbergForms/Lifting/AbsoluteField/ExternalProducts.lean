import GaussianModel.SteinbergForms.Lifting.AbsoluteField.ApproximateIsomorphism
import GaussianModel.SteinbergForms.Lifting.AbsoluteField.KunnethForFibres

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass SteinbergForms.Cycle Function Topology MeasureTheory
open Filter hiding curry
open RankTwoForms (ValuedField)
open Lin.Map (mem_image mem_preimage image_le_iff)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {U V W : Set Site} {α β α' β' I : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
  [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] {x big : ℝ}

def CloseOn (U : Set Site) (ε : ℝ) (φ : K.Map α β) (ψ : K.Map β α) (X : K.Sub α) (Y : K.Sub β) : Prop := ∃ A B,
  ((On U X ∧ On U Y) ∧ (On U φ.graph ∧ On U ψ.graph) ∧ On U A ∧ On U B) ∧ exc X A ≤ ε ∧ exc Y B ≤ ε ∧ A ≤ X ∧ (∀ v ∈ X, φ v ∈ Y) ∧
    (∀ v ∈ A, φ v ∈ B ∧ ψ (φ v) = v) ∧ ∀ v ∈ B, ψ v ∈ A ∧ φ (ψ v) = v

namespace CloseOn
variable {φ : K.Map α β} {ψ : K.Map β α} {X : K.Sub α} {Y : K.Sub β} {ε δ : ℝ}

theorem of (o : On U X ∧ On U Y) (p : On U φ.graph ∧ On U ψ.graph) (maps : ∀ v ∈ X, φ v ∈ Y) (le : exc X (ψ.comp φ - 1).ker + exc Y (φ.image X) ≤ ε) :
    CloseOn U ε φ ψ X Y := by
  let A := X ⊓ (ψ.comp φ - 1).ker
  have a : On U A := Class.inf _ o.1 (((Class.HasMap.comp p.2 p.1).sub .one).preimage (Class.bot _))
  rw [show exc X (ψ.comp φ - 1).ker = exc X A by simp [A, excess_eq_rank_sub_rank_inf₂]] at le
  have e {v} (p : v ∈ A) : ψ (φ v) = v := by simpa [sub_eq_zero] using p.2
  refine ⟨A, φ.image A, ⟨o, p, a, Class.HasMap.image p.1 a⟩, le.trans' (by simp), ?_, inf_le_left, maps, fun v p => ⟨mem_image.2 ⟨v, p, rfl⟩, e p⟩, fun _ k => ?_⟩
  · grw [excess_triangle₄ _ (φ.image X), Lin.Map.excess_image_le₄]; linarith
  obtain ⟨v, p, rfl⟩ := mem_image.1 k
  rw [e p]; exact ⟨p, rfl⟩

variable (h : CloseOn U ε φ ψ X Y)
include h

theorem close : Close ε φ ψ X Y := let ⟨A, B, _, k⟩ := h; ⟨A, B, k⟩

end CloseOn

namespace Frames

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {j : PartialFieldEmb F.const K} {𝒰 : Ultrafilter I}
  {e : G → ℝ} {X : Frames K n} {A B : K.Sub Unit} {D : SubField K}

theorem Box.stable {X : Bool → Frames K n} (R : Box X) {Y Z} (s : (X true).rep.Stable Y) (t : (X false).rep.Stable Z) (y : ∀ a, On (X false).sitesᶜ (Y a))
    (z : ∀ a, On (X true).sitesᶜ (Z a)) (o : ∀ c, On (X c).sitesᶜ A) : R.rep.Stable fun _ => box (Y _) (Z _) ⊓ A.pow _ := by
  rw [Rep.stable_iff] at s t ⊢
  refine ⟨fun a b r h => image_le_iff.2 fun v ⟨p, q⟩ => mem_preimage.2 ?_, fun a v m => ?_⟩
  · refine induction_pure (A := (X · |>.Y.nets)) true h ?_ (fun s t h k a b => by rw [R.rep.act_add h k]; exact add_mem a b) fun r h => ?_
    · rw [show R.rep.act a b 0 = 0 by simpa using R.rep.act_add (a := a) (b := b) (zero_mem _) (zero_mem _)]; exact zero_mem _
    have lies c := (compl_compl (X c).sites).symm ▸ (X c).lies (h c)
    replace p := mem_box.1 p
    simp only [Lin.Sub.mem_inf, mem_box, Lin.Sub.mem_pow, Prod.forall, R.act_pure h]
    exact ⟨⟨fun k => s.1 _ _ _ (h true) (mem_image.2 ⟨_, apply_mem_off (y _) (lies false) p.1 k, rfl⟩),
      apply_mem_off (z _) (lies true) fun k => t.1 _ _ _ (h false) (mem_image.2 ⟨_, p.2 k, rfl⟩)⟩, fun i k =>
        apply_mem_off (o true) (lies true) (v := fun _ => _) (fun i => apply_mem_off (o false) (lies false) (v := fun _ k => v (i, k)) (fun _ => Lin.Sub.mem_pow.1 q _) k) i⟩
  have p k := s.2 _ ((mem_box.1 m.1).1 k); have q k := t.2 _ ((mem_box.1 m.1).2 k)
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.sub_apply, sub_eq_zero] at p q ⊢
  exact funext fun z => (R.act_pure (s := 1) (X · |>.one_mem _) v z.1 z.2).trans (by simp [p, q])

end Frames
end SteinbergForms.Lifting.Field
