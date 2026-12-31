import GaussianModel.Foundations.LargeExtensions.Splitting.CommutingTilts

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Roots Topology
open Filter hiding map comap
variable {L Ω : Lin} [World L] [Tensor Ω] {ι G : Type} [Finite ι] [Group G] [TopologicalSpace G] [MeasurableSpace G]

structure Setting (L Ω : Lin) [World L] [Tensor Ω] (G : Type) [Group G] [TopologicalSpace G] where
  j : SitedFieldEmbedding L Ω
  ρ : Action G Ω
  N : SubField Ω
  fixed : ρ.fixed = j.range
  neutral {X : L.Sub Unit} : N (j X) → Neutral X

structure Leg (σ : Setting L Ω G) where
  u : Label Ω G
  T : Set Site
  countable : T.Countable
  on : u.In (On T)
  normal : σ.ρ.Normal u
  mem : u.In σ.N.toClass

namespace Leg
variable {σ : Setting L Ω G} (a b : Leg σ) {X Y : L.Sub ι} {Z : Ω.Sub ι} {V V' W : Set G} {S : Set Site} {ε : ℝ}

def copy (g : Equiv.Perm Site) : Leg σ := ⟨a.u.image (perm g), g '' a.T, a.countable.image g, a.on.copy g, a.normal.copy g, a.mem.perm_mem g⟩

variable [Complete Ω] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

def av : PartialRankEmbedding (On a.Tᶜ : Class Ω) L := (σ.j.toPartialRankEmbedding ⊤).symm.comp (image σ.ρ a.on) fun _ _ _ x => σ.fixed.le (a.normal.fixed_integral a.on x)

section
variable (z : On a.Tᶜ Z)
include z

theorem hasIntegral : a.u.HasIntegral (σ.ρ · Z) (σ.j (a.av Z)) :=
  ⟨(hasImage σ.ρ a.on z).1, ((σ.j.toPartialRankEmbedding ⊤).apply_symm_apply (σ.fixed.le (a.normal.fixed_integral a.on z))).symm⟩

end

omit [Complete Ω] in
theorem pos (v : MeasurableSet V) (m : V ∈ 𝓝 1) : 0 < rk (a.u V) := rk_event_pos (fun g V v => by rw [← a.normal g V v, Emb.rk_eq]) v m

variable [SecondCountableTopology G]

variable (d : Disjoint a.T b.T)
include d

def joint : Label Ω (G × G) := b.u.prod a.u fun V V' => On.indep (b.on V) (a.on V') d.symm

theorem av_event_eq_joint (w : MeasurableSet W) : σ.j (b.av (a.u W)) = a.joint b d {p | p.2 * p.1⁻¹ ∈ W} :=
  (b.hasIntegral (On.compl (a.on W) d.symm)).unique (b.u.hasIntegral_prod _ _ (w.preimage (by fun_prop))) fun t => a.normal t W w

theorem av_event_inv_comm (w : MeasurableSet W) : a.av (b.u W⁻¹) = b.av (a.u W) := by
  have e : b.joint a d.symm = (a.joint b d).map Prod.swap := Label.ext_prod (by simp [joint]) (by simp [joint])
  rw [← σ.j.eq_iff, a.av_event_eq_joint b d w, b.av_event_eq_joint a d.symm w.inv, e, Label.map_apply _ (by exact w.inv.preimage (by fun_prop))]; simp

omit d in
structure Summand (W : Set G) (c : Cut L) : Prop where
  disjoint : Disjoint a.T b.T
  measurable : MeasurableSet W
  eq : c.E = b.av (a.u W)
  splits {ι : Type} [Finite ι] {X : L.Sub ι} : a.u.Inv (σ.j X) → b.u.Inv (σ.j X) → c.Splits X

omit d

structure Over (X : L.Sub ι) : Prop where
  inv : a.u.Inv (σ.j X)
  off : On b.Tᶜ X

namespace Summand
variable {a b} {c : Cut L} (h : a.Summand b W c)
include h

theorem symm : b.Summand a W⁻¹ c :=
  ⟨h.disjoint.symm, h.measurable.inv, h.eq.trans (a.av_event_inv_comm b h.disjoint h.measurable).symm, fun x y => h.splits y x⟩

section
omit [SecondCountableTopology G]

theorem off : On b.Tᶜ (a.u W) := On.compl (a.on W) h.disjoint.symm
theorem rk_eq : rk c.E = rk (a.u W) := h.eq ▸ b.av.rk_eq h.off
end

theorem inf_le (v : MeasurableSet V) (v' : MeasurableSet V') (l : ∀ x ∈ V, ∀ y ∈ V', x * y⁻¹ ∈ W) : a.u V ⊓ b.u V' ≤ σ.j c.E := by
  have p : (a.joint b h.disjoint).map Prod.fst = b.u := Label.prod_fst ..
  have q : (a.joint b h.disjoint).map Prod.snd = a.u := Label.prod_snd ..
  rw [h.eq, a.av_event_eq_joint b h.disjoint h.measurable, ← p, ← q, Label.map_apply _ v, Label.map_apply _ v',
    ← Label.inter _ (measurable_snd v) (measurable_fst v')]
  exact Label.mono _ (h.measurable.preimage (by fun_prop)) fun p m => l _ m.1 _ m.2

end Summand
end Leg
end GaussianFoundations.Splitting
