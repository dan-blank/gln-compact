import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.MaassForms.RichFields.Specialisation
import GaussianModel.MaassForms.RichFields.SubfieldConstants

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {𝒰 : Ultrafilter I} {l l' : Filter I} {K : I → Lin} [∀ i, Tensor (K i)]
  {L Ω Ω' : Lin} [Tensor L] [Tensor Ω] [Tensor Ω'] {G : Type*} {s : G → Type} [∀ g, Finite (s g)] {S : Set Site}
  {c : ∀ i, SitedFieldEmbedding L (K i)} {B : ∀ i g, (K i).Sub (s g)} {j : SitedFieldEmbedding L Ω} {A : ∀ g, Ω.Sub (s g)}

section
variable {X : ∀ i, (K i).Sub ι} {k : SubField (FieldUltraproduct 𝒰 K)}

theorem exchangeable_ultralimit_of_copy (hS : S.Countable) (o : ∀ i, On S (X i)) {p : Perm Site} (d : Disjoint S (p '' S))
    (h : ∀ ε > 0, ∃ Θ, HasLim Θ ∧ k (ulim 𝒰 Θ) ∧ ∀ᶠ i in 𝒰, dist (turn (Θ i) (X i)) (perm p (X i)) < ε) : old k (ulim 𝒰 X) := by
  have := HasLim.of_on hS o
  replace o : On S (ulim 𝒰 X) := on_ultralimit (.of_forall o)
  refine (SubField.perm_iff p).1 (Nullstellensatz.Constants.baseConstant_of_on_of_follows (hS.image p) (On.image o p)
    (Nullstellensatz.Constants.follows_closed.of_dist fun ε pos => ?_))
  obtain ⟨Θ, _, m, n⟩ := h _ (half_pos pos)
  refine ⟨_, Nullstellensatz.Constants.follows_turn m (On.compl o d.symm), ?_⟩
  rw [dist_comm, ← ultralimit_turn, ← ultralimit_perm]
  exact (dist_ultralimit_le (n.mono fun _ => le_of_lt)).trans_lt (half_lt_self pos)

variable (l c X) in
def UniformlyExchangeable : Prop := ∃ (S : Set Site) (p : Perm Site), S.Countable ∧ (∀ i, On S (X i)) ∧ Disjoint S (p '' S) ∧
  ∀ ε > 0, ∃ Θ, ∀ᶠ i in l, dist (turn (c i Θ) (X i)) (perm p (X i)) < ε

theorem UniformlyExchangeable.of_forall [HasLim X] (h : ∀ p, ∀ ε > 0, ∃ Θ, ∀ᶠ i in l, dist (turn (c i Θ) (X i)) (perm p (X i)) < ε) : UniformlyExchangeable l c X :=
  let ⟨S, hS, o⟩ := HasLim.exists_on X
  let ⟨p, d⟩ := Site.exists_disjoint hS hS
  ⟨S, p, hS, o, d, h p⟩

theorem UniformlyExchangeable.exchangeable_ultralimit_of_uniformlyExchangeable [Complete L] (h : UniformlyExchangeable l c X) (le : 𝒰 ≤ l) : old (SitedFieldEmbedding.ulim 𝒰 c).range (ulim 𝒰 X) :=
  let ⟨_, _, hS, o, d, h⟩ := h
  exchangeable_ultralimit_of_copy hS o d fun ε pos => let ⟨Θ, n⟩ := h ε pos; ⟨(c · Θ), inferInstance, (SitedFieldEmbedding.ulim 𝒰 c).range_self Θ, le n⟩

end

variable (L s κ) in
structure NatExpr where
  eval : ∀ {M : Lin}, (∀ {ι : Type} [Finite ι], L.Sub ι → M.Sub ι) → (Perm Site → ∀ g, M.Sub (s g)) → M.Sub κ
  natural : ∀ {M M' : Lin} (φ : Hom M M') (c : ∀ {ι : Type} [Finite ι], L.Sub ι → M.Sub ι) A,
    φ (eval c A) = eval (fun X => φ (c X)) fun p g => φ (A p g) := by intros; simp [Lin.Sub.tens]

namespace NatExpr
variable (E : NatExpr κ L s)

abbrev value (j : SitedFieldEmbedding L Ω) (A : ∀ g, Ω.Sub (s g)) : Ω.Sub κ := E.eval (fun X => j X) fun p g => perm p (A g)

end NatExpr

variable (l c B j A) in
def HasLimitType : Prop := ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g : α → G) (C),
  Tendsto (fun i => rk (blockOf (B i) p g ⊓ c i C)) l (𝓝 (rk (blockOf A p g ⊓ j C)))

variable (l c B) in
def TypesConverge : Prop := ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g : α → G) (C),
  ∃ r, Tendsto (fun i => rk (blockOf (B i) p g ⊓ c i C)) l (𝓝 r)

variable (𝒰 c B) in
theorem hasLimitType_ultralimit [∀ g, HasLim (B · g)] : HasLimitType 𝒰 c B (.ulim 𝒰 c) fun g => ulim 𝒰 (B · g) := fun α _ p g C => by
  simpa [blockOf] using tendsto_rk_ultralimit 𝒰 fun i => blockOf (B i) p g ⊓ c i C

theorem TypesConverge.hasLimitType [∀ g, HasLim (B · g)] (h : TypesConverge l c B) (le : 𝒰 ≤ l) :
    HasLimitType l c B (.ulim 𝒰 c) fun g => ulim 𝒰 (B · g) := fun _ _ p g C =>
  let ⟨_, t⟩ := h p g C; tendsto_nhds_unique (t.mono_left le) (hasLimitType_ultralimit 𝒰 c B p g C) ▸ t

theorem hasLimitType_comp (σ : SitedFieldEmbedding Ω Ω') : HasLimitType l c B (σ.comp j) (fun g => σ (A g)) ↔ HasLimitType l c B j A := by
  refine forall₅_congr fun α _ p g C => ?_
  rw [← σ.rk_eq (_ ⊓ _)]; simp [blockOf, -Emb.rk_eq]

namespace HasLimitType
variable (h : HasLimitType l c B j A)
include h

theorem mono (le : l' ≤ l) : HasLimitType l' c B j A := fun _ _ p g C => (h p g C).mono_left le

theorem toLin {F : SubField Ω} (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), F (j X)) (a : ∀ g, F (A g)) :
    HasLimitType l c B (j.codRestrict F m) fun g => F.toLin (A g) := by
  rw [← hasLimitType_comp F.incl, show F.incl.comp (j.codRestrict F m) = j from SitedFieldEmbedding.ext fun _ _ _ => by simp]
  simpa only [F.incl_toLin (a _)]

variable [Complete L]

theorem sameType [l.NeBot] {j' : SitedFieldEmbedding L Ω'} {A'} (h' : HasLimitType l c B j' A') : SameType (j.transfer j') A A' := by
  rintro α _ p g _ ⟨C, -, rfl⟩
  rw [j.transfer_apply]; exact tendsto_nhds_unique (h' p g C) (h p g C)

end HasLimitType

theorem exists_realisation [Complete L] [IsRich L] [∀ i, Complete (K i)] [l.NeBot] [∀ g, HasLim (B · g)] (h : TypesConverge l c B) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding L Ω) (A : ∀ g, Ω.Sub (s g)), HasLimitType l c B j A ∧ j.range.adjoin A = ⊤ ∧
      (∀ g S, (∀ᶠ i in l, On S (B i g)) → On S (A g)) ∧ ((∀ g, UniformlyExchangeable l c (B · g)) → j.range.Swaps ⊤ ∧ IsRich Ω) := by
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le l
  let F := (SitedFieldEmbedding.ulim 𝒰 c).range.adjoin fun g => ulim 𝒰 (B · g)
  have a g : F (ulim 𝒰 (B · g)) := SubField.adjoin_self _ (fun g => ulim 𝒰 (B · g)) g
  let j := (SitedFieldEmbedding.ulim 𝒰 c).codRestrict F fun _ _ X => SubField.adjoin_const (SitedFieldEmbedding.range_self _ X)
  have r : j.range.image F.incl = (SitedFieldEmbedding.ulim 𝒰 c).range := by ext; simp [j]
  refine ⟨F.lin, inferInstance, inferInstance, j, _, (h.hasLimitType le).toLin _ a, top_unique fun ι _ X _ => ?_,
    fun g S o => F.incl.on_iff.1 ((F.incl_toLin (a g)).symm ▸ on_ultralimit (le o)), fun u => ?_⟩
  · rw [← SubField.adjoin_map_iff F.incl, r]; simp only [F.incl_toLin (a _)]; exact F.incl_mem X
  have w : j.range.Swaps ⊤ := by
    refine .of_image F.incl ?_
    rw [r, (SitedFieldEmbedding.rich_range _).swaps_iff_le_exchangeable]
    exact F.range_incl.le.trans (SubField.adjoin_le.2 ⟨le_baseConstantPart, fun g => (u g).exchangeable_ultralimit_of_uniformlyExchangeable le⟩)
  exact ⟨w, ⟨j.rich_range.packings.mono le_top, w.mono le_top le_rfl⟩⟩

end Maass
