import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open R
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {L L' : LimitField p} {σ : Type} {v x : Place p} {S S' W Q F : Set (Place p)} {g h : 𝔾 p}
  {a : 𝔾 p → ℤ_[p]}

theorem cc (hL : IsFld D L) : D.c * D.c ∈ L := hL.reached.N_le D.c_sq
theorem bdd_level (h : Bdd S) : ∃ T, (∀ K : Subgroup (𝔾 p), IsLevel K T) ∧ S ⊆ T :=
  ⟨_, fun _ => ((isLevel_pPlaces ⊤).union (isPrimeSet_primesOf ⊤ h)).mono le_top, fun v hv => .inr ⟨v, hv, 1, trivial, one_smul _ _⟩⟩
theorem c_mem_iff (hL : IsFld D L) (h : IsCStablePrimeSet D L S) : D.c • v ∈ S ↔ v ∈ S :=
  ⟨fun k => (h.stable.smul_mem_iff (cc hL)).1 (by rw [mul_smul]; exact h.cStable _ k), h.cStable v⟩
theorem cSet_union (h : IsCStablePrimeSet D L S) (h' : IsCStablePrimeSet D L S') : IsCStablePrimeSet D L (S ∪ S') := ⟨h.1.union h'.1, fun v => Or.imp (h.2 v) (h'.2 v)⟩
theorem cSet_sym (hL : IsFld D L) (h : IsPrimeSet L S) : IsCStablePrimeSet D L {v | v ∈ S ∨ D.c • v ∈ S} where
  stable g hg v := Or.imp (h.stable g hg v) fun k => by simpa [mul_smul] using h.stable _ (hL.conj_mem g hg) _ k
  finite := h.finite.subset (by rintro _ ⟨v, k | k, rfl⟩ <;> exact ⟨_, k, by simp⟩)
  cStable v k := k.symm.imp id fun k => by simpa [mul_smul] using h.stable _ (cc hL) _ k

variable (L) in
structure IsAdd (S W : Set (Place p)) (a : 𝔾 p → ℤ_[p]) : Prop where
  mul : ∀ g ∈ L, ∀ h ∈ L, a (g * h) = a g + a h
  cont : Continuous fun g : L.toSubgroup => a g
  unr : ∀ v ∉ S, ∀ g ∈ v.I, g ∈ L → a g = 0
  triv : ∀ v ∈ W, ∀ g ∈ v.D, g ∈ L → a g = 0

variable (L S W) in
def add : Submodule ℤ_[p] (𝔾 p → ℤ_[p]) where
  carrier := {a | IsAdd L S W a}
  zero_mem' := ⟨by simp, continuous_const, by simp, by simp⟩
  add_mem' a b := ⟨fun g hg h hh => by simp only [Pi.add_apply, a.1 g hg h hh, b.1 g hg h hh]; ring, a.2.add b.2,
    fun v hv g hg l => by simp [a.3 v hv g hg l, b.3 v hv g hg l], fun v hv g hg l => by simp [a.4 v hv g hg l, b.4 v hv g hg l]⟩
  smul_mem' t _ a := ⟨fun g hg h hh => by simp [a.1 g hg h hh, mul_add], continuous_const.mul a.2,
    fun v hv g hg l => by simp [a.3 v hv g hg l], fun v hv g hg l => by simp [a.4 v hv g hg l]⟩

namespace IsAdd
variable (k : IsAdd L S W a)
include k
def hom : L.toSubgroup →ₜ* Multiplicative ℤ_[p] := ⟨MonoidHom.mk' (fun g => .ofAdd (a g)) fun g h => k.mul g g.2 h h.2, k.cont⟩
theorem one : a 1 = 0 := map_one k.hom
theorem inv (hg : g ∈ L) : a g⁻¹ = -a g := map_inv k.hom ⟨g, hg⟩
theorem conj (hg : g ∈ L) (hh : h ∈ L) : a (g * h * g⁻¹) = a h := by
  rw [k.mul _ (mul_mem hg hh) _ (inv_mem hg), k.mul g hg h hh, k.inv hg]; ring
theorem mono {W'} (s : S ⊆ S') (w : W' ⊆ W) : IsAdd L S' W' a := ⟨k.1, k.2, fun v hv => k.3 v fun e => hv (s e), fun v hv => k.4 v (w hv)⟩
theorem cconj (hL : IsFld D L) (s : IsCStablePrimeSet D L S) (w : D.CStable W) : IsAdd L S W fun g => a (D.c * g * D.c⁻¹) where
  mul g hg h hh := by rw [← k.mul _ (hL.conj_mem g hg) _ (hL.conj_mem h hh), conj_mul]
  cont := (k.cont.comp (f := fun g : L.toSubgroup => ⟨D.c * g * D.c⁻¹, hL.conj_mem g g.2⟩) (by fun_prop) :)
  unr v hv g hg l := k.unr _ (mt (c_mem_iff hL s).1 hv) _ (Place.conj_mem_I_smul.2 hg) (hL.conj_mem g l)
  triv v hv g hg l := k.triv _ (w v hv) _ (Place.conj_mem_D_smul.2 hg) (hL.conj_mem g l)
end IsAdd

variable (D L) in
structure Kind (anti : Prop) (S W : Set (Place p)) (a : 𝔾 p → ℤ_[p]) : Prop extends IsAdd L S W a where
  anti : anti → ∀ g ∈ L, a (D.c * g * D.c⁻¹) = -a g

theorem IsAdd.minus (k : IsAdd L S W a) (hL : IsFld D L) (s : IsCStablePrimeSet D L S) (w : D.CStable W) (anti) :
    Kind D L anti S W fun g => a g - a (D.c * g * D.c⁻¹) :=
  ⟨(add L S W).sub_mem k (k.cconj hL s w), fun _ g hg => by rw [neg_sub, ← k.conj (cc hL) hg]; simp [mul_assoc]⟩

theorem extend (o : Aux.Onto L ℤ_[p] F Q) (hv : v ∈ F) (f : ↥(v.D ⊓ L) →ₜ* Multiplicative ℤ_[p]) :
    ∃ a, IsAdd L (v.prime L ∪ Q) (F \ v.prime L) a ∧ ∀ g (hg : g ∈ v.D ⊓ L), a g = (f ⟨g, hg⟩).toAdd := by
  classical
  obtain ⟨b, h1, h2, h3⟩ := o (fun _ : Unit => v) (fun _ => hv) (fun _ _ _ _ _ => rfl) fun _ => f
  obtain ⟨a, e⟩ : ∃ a : 𝔾 p → ℤ_[p], ∀ g (hg : g ∈ L), a g = (b ⟨g, hg⟩).toAdd :=
    ⟨fun g => if hg : g ∈ L then (b ⟨g, hg⟩).toAdd else 0, fun _ hg => dif_pos hg⟩
  have t : ∀ x ∈ F \ v.prime L, ∀ g ∈ x.D, g ∈ L → a g = 0 := fun x hx g hg l => (e g l).trans (h2 x hx.1 (fun _ => hx.2) _ hg)
  refine ⟨a, ⟨fun g hg h hh => ?_, Continuous.congr b.continuous fun g => (e g g.2).symm, fun x hx g hg l => ?_, t⟩, fun g hg => (e g hg.2).trans (h1 () _ hg.1)⟩
  · rw [e g hg, e h hh, e _ (mul_mem hg hh)]; exact map_mul b ⟨g, hg⟩ ⟨h, hh⟩
  · by_cases m : x ∈ F
    · exact t x ⟨m, fun k => hx (.inl k)⟩ g (x.I_le_D hg) l
    · exact (e g l).trans (h3 x (fun k => k.elim m fun k => hx (.inr k)) _ hg)

theorem exists_aux [Finite σ] {C : Ctx D} (hL : IsFld D L) {χ : σ → C.UnitValuedFunctions} (h : ∀ s, C.IsChar L (χ s) ∧ C.Nondeg L (χ s)) (hF : IsLevel ⊤ F) :
    ∃ Q, IsCStablePrimeSet D L Q ∧ Aux.Onto L ℤ_[p] F Q ∧ ∀ v ∈ Q, v ∉ F ∧ v.IsDeep L ∧ D.Good v ∧ ∀ s, C.Moves L (χ s) v := by
  obtain ⟨𝒜, op, de, mv⟩ := Ctx.exists_dense hL.reached fun s => ⟨.inl (h s).1, (h s).2⟩
  have op' : IsOpen (𝒜 ∩ {g | D.c⁻¹ * g * D.c ∈ 𝒜}) := op.inter (op.preimage (by fun_prop))
  have back : ∀ g ∈ L, D.c⁻¹ * g * D.c ∈ L := fun g hg => by
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (cc hL)) (hL.conj_mem g hg)) (cc hL)
  obtain ⟨Q, ax, dp, o⟩ := Aux.exists_onto (K := L) (𝒜 := 𝒜 ∩ {g | D.c⁻¹ * g * D.c ∈ 𝒜}) D.p_ne_two (D.K_complex.mono hL.reached.le_K) (hF.mono le_top)
    (.of_dense fun g hg => mem_closure_iff.2 fun U oU gU => by
      obtain ⟨x, xU, xA, xL⟩ := mem_closure_iff.1 (de hg) U oU gU
      obtain ⟨y, yU, yA, yL⟩ := mem_closure_iff.1 (de (a := D.c⁻¹ * x * D.c) ⟨back x xL.1, Subgroup.Normal.conj_mem' (H := epsKer p) inferInstance x xL.2 _⟩)
        {y | D.c * y * D.c⁻¹ ∈ U ∩ 𝒜} ((oU.inter op).preimage (by fun_prop)) (by simp [mul_assoc, xU, xA])
      exact ⟨_, yU.1, ⟨yU.2, by simpa [mul_assoc] using yA⟩, hL.conj_mem y yL.1, Subgroup.Normal.conj_mem (H := epsKer p) inferInstance y yL.2 _⟩)
  refine ⟨_, cSet_sym hL ax.primeSet, o.mono fun _ => .inl, fun v hv => ?_⟩
  have key : ∀ x : Place p, x.IsMoving → ∀ g ∈ 𝒜, g ∈ x.D → ∀ y ∈ L, D.Good (y • x) ∧ ∀ s, C.Moves L (χ s) (y • x) := fun x m g hg d y hy =>
    ⟨(D.good_smul (D.K_le_F (hL.reached.le_K hy))).2 ⟨m.not_mem_pPlaces, g, d, (mv g hg).2.1⟩,
      fun s => ((mv g hg).2.2 x d s).smul hL.reached.le_K (.inl (h s).1) hy⟩
  rcases hv with hv | hv <;> obtain ⟨q, qQ, ⟨y, hy, e⟩, ov, -, -, m⟩ := ax.frob _ hv
  · exact ⟨by simpa using ax.avoid v hv 1, dp v hv, e ▸ key q.w (ax.isMoving qQ) _ (m op').1 ov.isFrob.mem_D y hy⟩
  · refine ⟨by simpa using ax.avoid _ hv D.c⁻¹, ⟨Place.isMoving_smul.1 (dp _ hv).1, fun g hg => ?_⟩, ?_⟩
    · simpa using (dp _ hv).2 (x := D.c * g * D.c⁻¹) ⟨Place.conj_mem_D_smul.2 hg.1, hL.conj_mem g hg.2⟩
    · simpa [mul_smul, e] using key (D.c⁻¹ • q.w) (Place.isMoving_smul.2 (ax.isMoving qQ)) _ (m op').2
        (by simpa [Place.mem_D_smul, mul_assoc] using ov.isFrob.mem_D) _ (back y hy)

end ArtinSoluble.G.CharacterDominance
